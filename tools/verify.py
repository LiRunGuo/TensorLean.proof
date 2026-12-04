#!/usr/bin/env python3
"""Verify release boundary (0 Check/SMT/sorry/admit, 0 broken local imports/include_str) and optionally lake build."""
import re, sys, subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORBIDDEN_IMPORTS = re.compile(r'^\s*import\s+(Check|ErrorBound|HB|DLF|DRF|Alias|Smt)\b', re.M)
FORBIDDEN_TOKENS = re.compile(r'\b(sorry|admit|sorryAx|Smt\.trust)\b')
BLOCK_COMMENT = re.compile(r'/-[\s\S]*?-/')
LINE_COMMENT = re.compile(r'--[^\n]*')
IMP_LINE = re.compile(r'^\s*import\s+([^\s]+)', re.M)
INC_STR = re.compile(r'include_str\s+"([^"]+)"')
EXTERNAL_PREFIXES = {
    'PtxSem', 'Spec', 'Reconstruct', 'Frontend', 'Mathlib', 'Std', 'Init',
    'Lean', 'Batteries', 'ProofCore', 'CUDA', 'Triton', 'CuTe',
    'FlashAttention', 'FlashAttention3', 'FlashAttention4', 'DeepGemm',
}

def strip_lean_comments(txt: str) -> str:
    txt = BLOCK_COMMENT.sub('', txt)
    txt = LINE_COMMENT.sub('', txt)
    return txt

def main():
    goals = sorted(ROOT.glob('*/*/*/Goal.lean'))
    disproofs = sorted(ROOT.glob('*/*/*/BugDisproof.lean'))
    print(f'Found {len(goals)} Goal.lean and {len(disproofs)} BugDisproof.lean modules.')
    bad = 0
    for lf in sorted(ROOT.rglob('*.lean')):
        if '.lake' in lf.parts:
            continue
        raw = lf.read_text(errors='ignore')
        rel = lf.relative_to(ROOT)
        # Check forbidden imports/tokens (strip comments only when triggered)
        if FORBIDDEN_TOKENS.search(raw) or FORBIDDEN_IMPORTS.search(raw):
            code = strip_lean_comments(raw)
            if FORBIDDEN_IMPORTS.search(code):
                print(f'[BAD IMPORT] {rel}')
                bad += 1
            m = FORBIDDEN_TOKENS.search(code)
            if m:
                print(f'[BAD TOKEN:{m.group(0)}] {rel}')
                bad += 1
        # Check local import resolution (first 64KB covers all import headers cleanly)
        head = raw[:65536]
        for m in IMP_LINE.finditer(head):
            mod = m.group(1)
            clean = mod.replace('«', '').replace('»', '')
            parts = clean.split('.')
            if parts[0] in EXTERNAL_PREFIXES:
                continue
            if not ROOT.joinpath(*parts).with_suffix('.lean').exists():
                print(f'[UNRESOLVED IMPORT] {rel}: import {mod}')
                bad += 1
        # Check include_str paths
        if 'include_str' in raw:
            for m in INC_STR.finditer(raw):
                if not (lf.parent / m.group(1)).resolve().exists():
                    print(f'[BROKEN include_str] {rel}: {m.group(1)}')
                    bad += 1
    if bad:
        print(f'Static verification FAILED ({bad} issues).')
        sys.exit(1)
    print('Static verification PASSED (0 forbidden imports/tokens, 0 unresolved local imports, 0 broken include_str).')

    if '--build' in sys.argv:
        mods = ['.'.join(g.relative_to(ROOT).with_suffix('').parts) for g in goals + disproofs]
        cmd = ['lake', 'build'] + mods
        print('Running:', ' '.join(cmd[:6]), f'... ({len(mods)} targets)')
        sys.exit(subprocess.call(cmd, cwd=ROOT))

if __name__ == '__main__':
    main()

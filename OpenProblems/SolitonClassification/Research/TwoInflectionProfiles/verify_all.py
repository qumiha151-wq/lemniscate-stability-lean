"""Replay the four reflected profiles and the embedded sixfold profile."""
from certify import certify, ctx
from crossings import crossing_check

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python without -O so every certificate assertion is active.')
    ctx.prec=192
    for index in range(4):
        crossing_check(index,512 if index==3 else 256)
    certify(4)
    print('Verified four primitive two-inflection expanders and the twelve-sector embedded expander.')

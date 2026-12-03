"""Enumerate binary-row projections, checking each relabelling used for compression."""
from collections import Counter
import ctypes
from functools import cache, lru_cache
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile


@cache
def relabeller():
    root = Path(__file__).resolve().parents[1]
    nauty = root / '.local/nauty2_9_3'
    work = tempfile.TemporaryDirectory(prefix='cap77-binary-')
    library = Path(work.name) / 'binarycanon.so'
    objects = [nauty / '.libs' / (name + '.o')
               for name in ('nauty', 'naugraph', 'nautil', 'schreier', 'naurng')]
    subprocess.run(['cc', '-O2', '-shared', '-fPIC', '-I', str(nauty),
                    str(Path(__file__).with_name('Cap77NarrowBinaryCanon.c')),
                    *map(str, objects), '-o', str(library)], check=True)
    function = ctypes.CDLL(str(library)).binary_row_permutation
    function.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_uint32),
                         ctypes.POINTER(ctypes.c_uint32)]
    function.restype = ctypes.c_int
    return work, function


@lru_cache(maxsize=4096)
def bit_map(perm):
    move = {old: 1 << new for new, old in enumerate(perm)}
    return [sum(bit for old, bit in move.items() if x & (1 << old))
            for x in range(1 << len(perm))]


def relabel(h, masks):
    _, permute = relabeller()
    source = (ctypes.c_uint32 * len(masks))(*masks)
    target = (ctypes.c_uint32 * h)()
    assert permute(h, len(masks), source, target)
    perm = tuple(target)
    assert sorted(perm) == list(range(h))
    # The solver supplies only a permutation. Completeness survives any choice.
    move = bit_map(perm)
    return tuple(sorted(move[mask] for mask in masks))


@cache
def states(h):
    if h == 0:
        return {()}
    bit = 1 << (h - 1)
    found = set()
    for state in states(h - 1):
        mult = Counter(state)
        keys = sorted(mult)
        choices = [()] + [(i,) for i in keys] + list(combinations(keys, 2))
        choices += [(i, i) for i in keys if mult[i] >= 2]
        for selected in choices:
            masks = list(state)
            for old in selected:
                masks.remove(old)
                masks.append(old | bit)
            for fresh in range(3 - len(selected)):
                found.add(relabel(h, masks + [bit] * fresh))
    return found


@cache
def shapes(h):
    found = set()
    for state in states(h):
        total = sum(mask.bit_count() for mask in state)
        groups = []
        for i, mask in enumerate(state):
            degree = mask.bit_count()
            peers = [other for j, other in enumerate(state) if j != i and other & mask]
            left = total - degree - sum(other.bit_count() for other in peers)
            groups.append((degree, len(peers), left))
        found.add((total, tuple(sorted(Counter(groups).items()))))
    return tuple(sorted(found, reverse=True))

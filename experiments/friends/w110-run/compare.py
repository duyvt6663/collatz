"""Compare saved output, then observe both original N123 graph traversals."""
from pathlib import Path
import runpy
import sys

from graph import advance, bounds, explore, initial
from seeds import G, bits, lift


def output(name):
    lines = Path('logs', name+'.txt').read_text().splitlines()
    assert lines[-3].startswith('real ')
    return lines[:-3]


def compare_graph():
    allowed, path = explore((6, 0))
    assert not path
    roots = set(initial(bounds()))
    assert roots == {node for node, parent in allowed.items() if parent is None}
    limits = bounds()
    edges = set()
    for node in allowed:
        a, i, h, c = node
        j = (i+1) % 53
        for b in (range(7) if not j else [a]):
            if not j and (a, b) == (6, 0):
                continue
            out = advance(G[b][j], h, c)
            if out is None:
                continue
            p, q = out
            num, den = limits[b, j]
            if q*den < num << p:
                child = b, j, p, q
                assert child in allowed
                edges.add((node, child))

    # The first pop sees all of Astra's roots. Each subsequent append
    # records one edge, including edges ending at already visited nodes.
    remaining = None
    passes = []

    def observe(frame, event, arg):
        nonlocal remaining
        if frame.f_code.co_name != 'verify':
            return
        if event == 'c_call' and remaining is None and arg.__name__ == 'pop':
            todo = frame.f_locals['todo']
            assert len(todo) == len(roots) and set(todo) == roots
            remaining = edges.copy()
        elif remaining is not None and event == 'c_return' and arg.__name__ == 'append':
            env = frame.f_locals
            remaining.remove((env['state'], env['todo'][-1]))
        elif event == 'return':
            assert remaining == set()
            assert frame.f_locals['seen'] == allowed.keys()
            passes.append(frame.f_locals['explicit'])
            remaining = None

    sys.setprofile(observe)
    try:
        ref = runpy.run_path('astra/graph.py')
    finally:
        sys.setprofile(None)
    assert passes == [False, True]
    print("matched twice:", len(roots), "roots,", len(allowed), "states,", len(edges), "edges")
    return ref


if __name__ == '__main__':
    assert output('join') + output('crosscheck') == output('seeds')[:-1]
    from astra import join
    for row in output('join')[:-1]:
        size, exponent, word = row.split()
        gaps = sum((G[int(letter)] for letter in word), ())
        r, b, _, place = lift(0, 0, 1, 1, bits(gaps), 1)
        x = r if b % 2 else r+place
        assert (x, word) == join.minimum(int(size))
        assert x.bit_length()-1 == int(exponent)
    print("W110 output and full minima matched")
    extra = output('extras')
    assert extra[1:3] == output('verify')
    assert extra[3:6] == output('triples')[:3]
    totals = [' '.join(line.split()[:2]) for line in output('low')[2:]]
    assert totals == output('crosscheck')[1:]
    print("W108, W111 and low-seed totals matched")
    ref = compare_graph()
    nodes, path = explore()
    from graph import witness
    u, v, *_ = witness(path)
    assert u == tuple(map(int, ref['u'])) and v == tuple(map(int, ref['v']))
    print("N123 witness words matched")

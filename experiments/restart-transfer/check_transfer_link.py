"""Direct finite arithmetic checks of the restart and composition identities."""


def step(x, a):
    b, p = x
    w = 2 if a else 8
    h, = [i for i in range(w) if (b + p*i) % w == int(a)]
    v = b+p*h
    return h, ((3*v-1)//2, 3*p) if a else (9*v//8, 9*p)


def check(length):
    pairs = triples = steps = 0
    paths = []
    for time in range(1 << length):
        w = [(time >> j) & 1 for j in range(length)]
        offsets = [0] + [j for j in range(2, length+1) if w[j-2:j] == [0, 1]]
        paths.clear()
        mm = {}
        cc = {}
        for d in offsets:
            nodes, digits = [(13, 27)], []
            for a in w[d:]:
                h, node = step(nodes[-1], a)
                nodes.append(node)
                digits.append(h)
            for e,x,y in paths:
                m = 3**sum(2-a for a in w[e:d])
                for i,(b,p) in enumerate(nodes):
                    a,q = x[d-e+i]
                    c,rem = divmod(a,p)
                    assert q==m*p and rem==b and 0<=c<m
                    cc[e,d,d+i]=c
                    if i:
                        assert (2 if w[d+i-1] else 8)*c + digits[i-1] == prev + m*y[d-e+i-1]
                        steps += 1
                    prev = c
                mm[e,d]=m
                pairs += 1
            paths.append((d, nodes, digits))
        for a in offsets:
            for b in offsets:
                for c in offsets:
                    if a<b<c:
                        assert mm[a,c]==mm[a,b]*mm[b,c]
                        for i in range(c,length+1):
                            assert cc[a,c,i]==mm[b,c]*cc[a,b,i]+cc[b,c,i]
                            triples += 1
    print(1<<length, 'row words,', pairs, 'restart pairs,', steps, 'carry balances,',
          triples, 'nested identities')


if __name__ == '__main__':
    check(14)

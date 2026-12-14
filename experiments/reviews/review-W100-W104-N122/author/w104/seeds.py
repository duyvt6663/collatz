"""Count all seeds surviving q whole blocks, allowing arbitrary lengths."""
from collections import Counter

def census(limit):
    counts = Counter()
    records = {}
    def visit(r, step, b, slope, word):
        # seeds r+step*t map to b+slope*t, 0 <= t <= top
        top = (limit-r)//step
        q = len(word)
        counts[q] += top+1
        if q not in records or records[q][0]>r:
            records[q] = (r, word, b)
        if not top:
            p = ((b+1)&-(b+1)).bit_length()-1
            if p>=9:
                y, rem = divmod(3**(p+1)*((b+1)>>p)-1, 16)
                if rem==0:
                    visit(r,step,b=y,slope=1,word=word+[p-1])
            return
        for p in range(9,(b+slope*top+1).bit_length()):
            mod = 1<<(p+4)
            factor = 3**(p+1)
            digit = ((1<<p)*pow(factor,-1,16)-1-b)*pow(slope,-1,mod)%mod
            if digit>top:
                continue
            y, rem = divmod(factor*(b+slope*digit+1)-(1<<p), mod)
            assert rem==0
            visit(r+step*digit,step*mod,y,slope*factor,word+[p-1])
    visit(1,1,1,1,[])
    return counts, records

def direct(x):
    lengths = []
    while True:
        p = 0
        y = x
        while y%2:
            y = (3*y+1)//2
            p += 1
        for bit in (0,1,0,0):
            if p<9 or y%2!=bit:
                return lengths, x
            y = (3*y+1)//2 if bit else y//2
        lengths.append(p-1)
        x = y

if __name__=="__main__":
    small = 2**18+39
    assert census(small)[0] == Counter(q for x in range(1, small+1)
                                      for q in range(len(direct(x)[0])+1))
    totals, records = census(2**76)
    print(sorted(totals.items()))
    for q,(seed,word,y) in records.items():
        print(q, seed, word, y)
        got, end = direct(seed)
        assert got[:q]==word
        if q==max(totals):
            assert (got,end)==(word,y)

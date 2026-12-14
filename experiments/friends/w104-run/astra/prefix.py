"""Enumerate parity prefixes independently of the block residue recursion."""
from collections import Counter
from seeds import direct

def candidates(n, seed=0, power=1, image=0, slope=1, ones=0, tail=()):
    if n==0:
        yield seed or power
        return
    if tail:
        choices = [(tail[0],0,tail[1:])]
    else:
        choices = [(1,ones+1,())]
        if ones>=9:
            choices.append((0,0,(1,0,0)))
    for bit, run, rest in choices:
        d = (image-bit)%2
        next_image = (3**bit*(image+d*slope)+bit)//2
        yield from candidates(n-1,seed+d*power,2*power,next_image,
                              slope*3**bit,run,rest)

if __name__=="__main__":
    seeds = list(candidates(76))
    assert len(set(seeds))==len(seeds)
    result = Counter()
    winners = []
    for seed in seeds:
        word, end = direct(seed)
        result[len(word)]+=1
        if len(word)>=6:
            winners.append(seed)
    print(len(seeds),sorted(result.items()),len(winners),min(winners))
    assert len(winners)==23 and max(result)==6
    assert min(winners)==886236482089156874751

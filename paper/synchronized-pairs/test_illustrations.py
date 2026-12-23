"""Check the numerical examples in all fifteen figures in Synchronized pairs in the Collatz map."""
from fractions import Fraction as F
from unittest import TestCase
import framework
from mergers import Row
from visits import Supply
from check_windows import choose_lag, lag_shares, required_intervals


def record(v, n):
    path = [(v, 0)]
    for _ in range(n):
        x, j = path[-1]
        path.append(((3*x+1)//2 if x % 2 else x//2, j+x%2))
    return path


def first_meeting(x, y, until):
    left, right = record(x, until), record(y, until)
    return next(i for i in range(until+1) if left[i] == right[i])


class IllustrationTests(TestCase):
    def test_meeting(self):
        self.assertEqual(record(12,3), [(12,0),(6,0),(3,0),(5,1)])
        self.assertEqual(record(13,3), [(13,0),(20,1),(10,1),(5,1)])
        self.assertEqual([record(v,1)[-1] for v in (3,10)], [(5,1),(5,0)])

    def test_matrix(self):
        d = {v:record(v,3)[-1] for v in range(1,14)}
        kept = [v for v in d if d[v][0]>2]
        self.assertEqual(kept,[3,6,7,9,10,11,12,13])
        self.assertEqual([(i,j) for i in kept for j in kept if i!=j and d[i]==d[j]],
                         [(12,13),(13,12)])

    def test_correction(self):
        self.assertEqual(first_meeting(86,89,11),11)
        paths = [[F(v<<i,3**j)-x for i,(v,j) in enumerate(record(x,11))]
                 for x in (86,89)]
        self.assertEqual(paths[0], [F(z,243) for z in
            (0,0,162,270,270,414,414,606,606,606,606,1630)])
        self.assertEqual(paths[1], [F(z,243) for z in
            (0,81,81,189,261,261,261,261,645,901,901,901)])
        self.assertEqual(paths[0][-1]-paths[1][-1],3)

    def test_early_loss(self):
        labels={v:record(v,15) for v in range(1,300)}
        for i,expected in [(5,[292,293,294]),(9,list(range(290,295))),
                           (15,[290,291,292,293,294,299])]:
            self.assertEqual([x for x in labels if labels[x][i]==labels[293][i]],expected)
        # Recompute each group independently at every step.
        weight={v:F(int(v%3==2)) for v in labels}
        for i in range(1,16):
            groups={}
            for v in labels:
                groups.setdefault(labels[v][i],[]).append(v)
            for group in groups.values():
                quota=max(0,F(50*sum(v%3==2 for v in group)-17*len(group),33))
                prev=sum(weight[v] for v in group)
                self.assertLessEqual(quota,prev)
                if prev:
                    for v in group:
                        weight[v]*=quota/prev
            if i==5:
                self.assertEqual(weight[293],0)
            if i==9:
                self.assertEqual(weight[290],F(5,11))
        self.assertEqual([weight[v] for v in [290,293,299]],[F(5,11),0,1])

    def test_time_bounds(self):
        row=Row(coefficients=())
        self.assertEqual(len(row.paths),638)
        self.assertEqual([[row.cap[i,row.paths[v][i]] for i in (4,19)]
                          for v in (57722,59351)],[[193,579],[409,193]])

    def test_supply(self):
        row=Row(coefficients=())
        s=Supply(row)
        allowed,_=s.prune(s.paths,[(1,F(22)),(2,F(24))])
        for x,group,need in [(58913,{58913},113),(58919,{58919,59051},381)]:
            self.assertEqual(s.demands(x,allowed,[(2,F(24))])[frozenset(group)],need)
            self.assertTrue(group <= row.groups[33,(296,16)])
        self.assertEqual(row.cap[33,(296,16)],450)
        self.assertEqual(113+381-450,44)

    def test_budgets(self):
        s=Supply(Row(coefficients=()))
        first,second=(1,F(22)),(2,F(24))
        for rules,target in [([first],7817),([second],6265),([first,second],4556)]:
            _,_,upper,witness=s.search(rules)
            self.assertEqual((upper,sum(witness.values())),(target,target))
        self.assertEqual(6265-4556,1709)

    def test_prefixes(self):
        kept={(i,j) for i in range(8) for j in range(8) if i//2+j//2<2}
        self.assertEqual(kept,{(a+i,b+j) for (a,b) in ((0,0),(0,2),(2,0))
                              for i in range(2) for j in range(2)})
        self.assertEqual(len(kept),12)
        self.assertIn((2,1),kept)
        self.assertNotIn((2,2),kept)

    def test_comparison(self):
        left=framework.joint(17,67)
        right=framework.joint(72,199)
        self.assertEqual(left['original_upper'],F(7748,1089))
        self.assertEqual(right['grouped'],F(25,121))
        for values,answer in [(left,F(6692,1089)),(right,F(256,121))]:
            for key in ('tree_grouped','restricted_upper','paired'):
                self.assertEqual(values[key],answer)

    def test_crossing(self):
        q=[F(1<<i,3**j) for i,(_,j) in enumerate(record(12,5))]
        self.assertEqual(q,[1,2,4,F(8,3),F(16,9),F(32,9)])
        self.assertEqual([i for i in range(1,6) if q[i-1]<3<=q[i]],[2,5])

    def test_mergers(self):
        for x,y,i,expected in [(228,229,3,(86,1)),(229,230,5,(65,2)),
                               (230,236,14,(11,6))]:
            self.assertEqual(first_meeting(x,y,14),i)
            self.assertEqual(record(x,i)[i],expected)
        for i,group in [(3,[228,229]),(5,[228,229,230]),(14,[228,229,230,236])]:
            u=record(228,i)[i]
            self.assertEqual([x for x in range(1,237) if record(x,i)[i]==u],group)

    def test_lag(self):
        path=record(27,7)
        self.assertEqual([v for v,_ in path],[27,41,62,31,47,71,107,161])
        self.assertEqual([v for v,_ in path if v%2][3],47)
        self.assertEqual(path[4][1],3)

    def test_finite_boundary_and_capacity(self):
        k,price=choose_lag(1)
        self.assertEqual((k,price),(17,F(129140163,134217728)))
        b=lag_shares(1,1+2**180,180,k)
        self.assertEqual(b["growth"],0)
        self.assertEqual(b["boundary"],(4**90-4**73*3**17)/(F(4**90-3**90)))
        self.assertGreater(b["boundary"],F(992,1000))
        self.assertEqual(required_intervals(10**10,10**18,1,30,1),(17,235))
        for p in (234,235):
            n=k+(k+1)*(30+p)
            d=10**10*(1-price)
            self.assertEqual(10**18*n**3>(9*d/8)**3 and
                             10**18*n**2>(3*d/4)**3,p==235)

    def test_cubic_cutoff(self):
        from collections import Counter
        count=Counter()
        n_pairs=0
        best=0
        for u in range(1,67**3//27+1):
            key=record(u,17)[-1]
            if key[0]>2:
                n_pairs+=2*count[key]+1
                count[key]+=1
            if u<=130:
                self.assertEqual(sum(v*v for v in count.values()),n_pairs)
            if u==67:
                self.assertEqual(n_pairs,27)
            self.assertLessEqual(n_pairs*67**3,27*u**3)
            if n_pairs*67**3==27*u**3 and not best:
                best=u
        self.assertEqual(best,67)

    def test_deletions(self):
        d={v for v in range(1,2**9*11//27+1) if record(v,9)[9]==(11,3)}
        self.assertEqual(d,{196,197,198,200,202,204,205})
        self.assertEqual(record(179,3)[-1],(202,2))
        for h,want in [(set(),[7,3,1]),({196},[6,2,1]),({197},[6,3,1])]:
            counts=[sum((v-202)%(3**i)==0 for v in d-h) for i in range(3)]
            self.assertEqual(counts,want)
            self.assertEqual(sum(10000*y>3522*x for x,y in zip(counts,counts[1:])),1)

    def test_two_cutoffs(self):
        d=[x for x in range(1,151) if record(x,16)[-1]==(4,7)]
        self.assertEqual(d,list(range(98,103)))
        self.assertEqual([x for x in d if x<=100],[98,99,100])
        self.assertEqual([x for x in d if x%3==2],[98,101])
        self.assertEqual([x for x in range(1,101,2)
                          if record(x,17)[-1]==(4,8)], [65,67])

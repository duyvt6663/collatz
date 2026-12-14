import unittest
from crossings import label, step, odd, jump, compact, flat, census


class Tests(unittest.TestCase):
    def test_crossing_labels_and_steps_independently(self):
        for x in range(3,20001,2):
            B=1<<x.bit_length()
            y=x
            traces=[]
            for i in range(x.bit_length()):
                y=(3*y+1)//2 if y&1 else y//2
                traces.append(y)
            self.assertEqual(label(x),traces[0]>B and min(traces)>B//2 and x%4==3)
            hit=odd(x)
            while hit!=1 and not label(hit):
                hit=odd(hit)
            z,cost=jump(x)
            self.assertEqual(hit,z)
            self.assertLessEqual(z.bit_length(),x.bit_length()+int(label(x)))
            self.assertLessEqual(cost,3**(x.bit_length()+int(label(x))))

    def test_the_minus_cycle_can_hide_within_one_level(self):
        self.assertEqual(flat([5,7],-1),(-1,3))
        self.assertEqual(flat([1],1),(1,1))
        self.assertFalse(any(label(x,-1) for x in [5,7]))
        self.assertEqual(odd(5,-1),7)
        self.assertEqual(odd(7,-1),5)

    def test_all_odd_prefixes_produce_large_but_genuine_finite_rises(self):
        for k in range(2,80):
            x=2**k-1
            self.assertTrue(label(x))
            for _ in range(k):
                x=step(x)
            self.assertEqual(x,3**k-1)

    def test_sparse_graph_replays_exactly(self):
        self.assertEqual(compact(27)[-1],1)
        self.assertEqual(census(10)[:2],(86,37))
        self.assertEqual(census(20)[:2],(87382,13682))

    def test_the_exact_frontier_product_includes_dips(self):
        from crossings import frontier
        self.assertEqual(frontier(5)[0],[3,1,1,1,1,1,0])

    def test_no_constant_bound_on_successive_upward_edges(self):
        for k in range(12,121):
            x=2**k-1
            for i in range(k//12):
                x,_=jump(x)
                self.assertEqual(x.bit_length(),k+1+i)

    def test_direct_shortcut_trajectories_reproduce_each_distinct_record(self):
        from crossings import frontier
        # Test membership using the next k values in a full trajectory.
        layers=[set() for _ in range(48)]
        for x in range(3,1<<20,4):
            if 3*x+1<=2<<20:continue
            path=[x]
            while path[-1]!=1:
                v=path[-1]
                path.append((3*v+1)//2 if v%2 else v//2)
            old=19
            for i,v in enumerate(path[:-1]):
                k=v.bit_length()
                if k<=old or v%4!=3 or path[i+1]<=1<<k:
                    continue
                if min(path[i+1:i+k+1])<=1<<(k-1):
                    continue
                if i>0 and old==19:break
                self.assertEqual(k,old+1)
                layers[k].add(v)
                old=k
        obs=list(map(len,layers[20:34]))
        self.assertEqual(obs,[13682,5117,1982,811,364,165,77,37,13,5,2,2,1,0])
        self.assertEqual(obs,frontier(20)[0])
        self.assertFalse(any(layers[34:]))

    def test_proposed_size_bound_through_23_bits(self):
        from crossings import frontier
        for k in range(2,24):
            sizes,_=frontier(k)
            self.assertEqual(sizes[-1],0)
            for h,r in enumerate(sizes):
                self.assertLessEqual(r<<h,1<<k)

    def test_example_and_the_smallest_nontrivial_minus_loop(self):
        self.assertEqual(compact(27),[27,31,47,107,91,103,175,251,479,719,23,1])
        self.assertEqual([label(x) for x in compact(27)[:-1]],[True]*11)
        self.assertTrue(any(label(x,-1) for x in [17,25,37,55,41,61,91]))

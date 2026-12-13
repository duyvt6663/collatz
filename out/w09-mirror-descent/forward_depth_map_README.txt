Exact binary (forward) W06 filter maps, depth 20.

Files:
  forward_depth_map_plus.bin   sign +1 (3n+1 map)
  forward_depth_map_minus.bin  sign -1 (3n-1 map)

Format: one byte per ODD residue class a mod 2^20, indexed i = (a-1)//2,
i = 0 .. 524287.  The byte is the exact first forward-descent depth
1..20, or 255 if no iterate is below the start through depth 20.  Even
classes are omitted because a least counterexample is odd.

The representative used for each class is (2^71 + a), which is above the W06
exactness bound.  The two signs have identical counts by depth, but the class
sets are disjoint at every tested depth: see forward_class_set_comparison.tsv
(intersection 0 for every first-descent depth and for the survivor set).

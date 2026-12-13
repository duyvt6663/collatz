Exact W06 ternary (reverse) residue maps, depth 20.

Files:
  reverse_depth_map_plus.bin   sign +1 (3n+1 map)
  reverse_depth_map_minus.bin  sign -1 (3n-1 map)

Format: one byte per residue class r = 0 .. 4782968, r = n mod 3^14.
  byte 0     : class is ineligible because n is a multiple of 3
  byte 1..20 : first reverse descent depth for that class
  byte 255   : no reverse descent through depth 20 (the W06 survivor)
No header; file length is exactly 4782969 bytes.

For the 3n-1 map, reverse_depth_map_minus[r] equals
reverse_depth_map_plus[(-r) mod 4782969] for every r (checked by
validate_filters.py at depths 8, 12, 16, 20).  Counts are in
filter_depth_classes.tsv.  These maps are class-level only: a residue
class does not determine a 3n-1 basin, as class_basin_probe.tsv shows.

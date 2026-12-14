import sys; sys.path.insert(0,'verbatim')
from crossings import label
print('3x-1 labels on cycle {5,7}:',[x for x in (5,7) if label(x,-1)])
print('3x-1 labels on the 17-cycle:',[x for x in (17,25,37,55,41,61,91) if label(x,-1)])

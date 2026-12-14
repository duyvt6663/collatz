from path_records import orbit, labels
for n in (1980976057694848447, 319804831, 77566362559):
    L=labels(orbit(n)); print(n, [k for i,k,v in L])

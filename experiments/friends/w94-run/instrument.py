"""Build a second, counter-only variant in scratch. Never edit the replay."""
from pathlib import Path
import subprocess
assert __debug__
source=Path('astra/interval.cpp').read_text()
def patch(a,b):
    global source
    assert source.count(a)==1
    source=source.replace(a,b)

patch('int maxdrop=0;', '''int maxdrop=0;
    L cut[3][151]={},directCut[3][151]={},drop[1054]={};''')
patch('if(y<x){maxdrop','if(y<x){++drop[n];maxdrop')
patch('if(y<x||y>6*x)return;', 'if(y<x||y>6*x){++directCut[y<x?1:0][j];return;}')
patch('>Q*y)return;', '>Q*y){++directCut[2][j];return;}')
patch('if(a<Q)return;', 'if(a<Q){++cut[a?1:0][j];return;}')
patch('if(a<need)return;', 'if(a<need){++cut[2][j];return;}')
patch('total.nodes+=w.nodes;', '''total.nodes+=w.nodes;
            for(int i=0;i<3;i++)for(int j=0;j<=150;j++){
                total.cut[i][j]+=w.cut[i][j];
                total.directCut[i][j]+=w.directCut[i][j];
            }
            for(int j=82;j<=1053;j++)total.drop[j]+=w.drop[j];''')
patch('return total.passing[endstep]!=0;',r'''
    for(int j=0;j<=76;j++)
        printf("tree %d %llu %llu %llu\n",j,P(total.cut[0][j]),P(total.cut[1][j]),P(total.cut[2][j]));
    for(int j=76;j<=150;j++)
        printf("direct %d %llu %llu %llu\n",j,P(total.directCut[0][j]),P(total.directCut[1][j]),P(total.directCut[2][j]));
    for(int j=82;j<=1053;j++)if(total.drop[j])
        printf("first %d %llu\n",j,P(total.drop[j]));
    return total.passing[endstep]!=0;''')
Path('scratch/instrumented.cpp').write_text(source)
subprocess.run(['c++','-O3','-std=c++17','-pthread','scratch/instrumented.cpp',
                '-o','scratch/instrumented'],check=True)

// Independent integer cover for W85. Each node starts at an actual integer.
// Build with assertions enabled. See REPORT.md for the inequalities.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <thread>
#include <vector>
#ifdef NDEBUG
#error This audit requires assertions
#endif
using Wide = unsigned __int128;
using Word = uint64_t;
constexpr Wide biggest = ~Wide(0);
constexpr Word unit = Word(1) << 42;
constexpr int maxTree = 72;
constexpr int maxSteps = 220;
constexpr int maxK = 9;

Wide B = Wide(2075) << 60;
int sign = 1, depth = maxTree, steps = maxSteps, digits = maxK, back = 24;
// F = 2^shift, D = B/F * 2^extra. Small tests use F=1.
int shift = 30, extra = 0;
Wide three[maxTree+1];
Word weight[maxTree+1][maxTree+1];
using Levels = std::array<std::vector<Wide>, maxK+1>;
Levels threshold;

Wide ceildiv(Wide a, Wide b) {
    return a ? (a-1)/b+1 : 0;
}
Word narrow(Wide a) {
    assert(a <= UINT64_MAX);
    return Word(a);
}
Wide oddStep(Wide y) {
    assert(y && (y&1) && y <= (biggest-1)/3);
    return (sign == 1 ? 3*y+1 : 3*y-1)/2;
}

void setup() {
    three[0] = 1;
    for (int i=1; i<=maxTree; ++i) three[i] = three[i-1]*3;
    Wide D = (B >> shift) << extra;
    assert(D <= unit && (B >> shift) << shift == B);
    for (int n=0; n<=depth; ++n)
        for (int a=0; a<=n; ++a)
            weight[n][a] = Word(std::min<Wide>(UINT64_MAX,ceildiv(D<<n,three[a])));

    // Minimum allowed y in each residue according to all inverse paths of
    // at most h shortcut steps containing at most k inverse odd steps.
    for (int k=0; k<=digits; ++k) threshold[k].assign(narrow(three[k]),B);
    Levels prev = threshold;
    for (int h=1; h<=back; ++h) {
        prev.swap(threshold);
        for (int k=0; k<=digits; ++k) {
            int m = int(three[k]);
            for (int r=0; r<m; ++r) {
                Wide need = std::max(B,ceildiv(prev[k][2*r%m],2));
                int z = 2*r-sign;
                if (k && z%3 == 0) {
                    assert(z>0);
                    Wide parent = prev[k-1][(z/3)%(m/3)];
                    assert(parent <= (biggest-1)/3);
                    need = std::max(need,ceildiv(sign==1 ? 3*parent+1 : 3*parent-1,2));
                }
                threshold[k][r] = need;
            }
        }
    }
}
Wide minimum(Wide y, int a) {
    int k = std::min(a,digits);
    return threshold[k][narrow(y % three[k])];
}

// Starts x + i*2^n <= last; images y + i*3^a. last need not be attained.
struct Class {
    Wide x, last, y;
    Word cost;
    int n, a;
};
std::vector<Class> frontier;
struct Count {
    Wide nodes=0, direct=0, open=0;
    int longest=0;
    void add(const Count& c) {
        nodes+=c.nodes;
        direct+=c.direct;
        open+=c.open;
        longest=std::max(longest,c.longest);
    }
    void unresolved(const Class& c) {
        ++open;
        // Small exhaustive tests compare individual starts, or low bits at H=20.
        if (shift==0 && c.n>depth) {
            std::cout << "x " << narrow(c.x) << '\n';
        } else if (shift==0) {
            for (Wide x=c.x; x<=c.last; x+=Wide(1)<<c.n)
                std::cout << "x " << narrow(x) << '\n';
        } else if (depth<=20) {
            std::cout << "r " << narrow(c.x% (Wide(1)<<c.n)) << '\n';
        }
    }
    void singleton(Class c) {
        ++direct;
        // Convert the previous upper bound on D*sum(x/u) to unit*sum(B/u).
        Wide total = ceildiv(Wide(c.cost)<<(42+shift),c.x<<extra);
        while (c.n < steps) {
            if (c.y & 1) {
                total += ceildiv(B*unit,c.y);
                ++c.a;
                longest=std::max(longest,c.a);
                if (625*total <= Wide(343)*unit*c.a) return;
                c.y = oddStep(c.y);
            } else c.y /= 2;
            ++c.n;
            if (c.y < minimum(c.y,c.a)) return;
        }
        unresolved(c);
    }

    void search(Class c, bool makeJobs=false) {
        if (makeJobs && c.n==21) {
            frontier.push_back(c);
            return;
        }
        ++nodes;
        longest=std::max(longest,c.a);
        Wide stride = Wide(1)<<c.n;
        Wide dy = three[c.a];
        Wide need = minimum(c.y,c.a);
        if (c.y < need) {
            Wide skip = ceildiv(need-c.y,dy);
            if (skip > ((c.last-c.x)>>c.n)) return;
            c.x += skip << c.n;
            c.y += skip*dy;
            assert(c.y>=need);
        }
        if (steps>depth && c.last-c.x < stride) {
            singleton(c);
            return;
        }
        if (c.n==depth) {
            unresolved(c);
            return;
        }
        // Split in increasing start order. One child may already be empty.
        for (int bit=0; bit<=1; ++bit) {
            Wide x = c.x + bit*stride;
            if (x>c.last) break;
            Wide y = c.y + bit*dy;
            if (!(y&1)) {
                if (c.n) search({x,c.last,y/2,c.cost,c.n+1,c.a},makeJobs);
                continue;
            }
            Word w = weight[c.n][c.a];
            assert(w < (Word(1)<<48) && c.cost < (Word(1)<<54));
            Word z = c.cost + w;
            if (sign<0) z += narrow(ceildiv(c.cost,3*B));
            assert(z < (Word(1)<<54));
            Word high = (625*z / (343*(c.a+1))) >> extra;
            if ((x>>shift)>high) continue;
            Wide end = std::min(c.last,((Wide(high)+1)<<shift)-1);
            search({x,end,oddStep(y),z,c.n+1,c.a+1},makeJobs);
        }
    }
};

int main(int argc,char** argv) {
    if (argc!=2 && argc!=8) {
        std::cerr << "usage: independent workers [small_B_or_0 sign depth steps digits back]\n";
        return 2;
    }
    int workers = std::stoi(argv[1]);
    assert(1<=workers && workers<=9);
    if (argc==8) {
        int small = std::stoi(argv[2]);
        assert(workers==1 && 0<=small && small<=1000000);
        if (small) {
            B=small;
            shift=0;
            extra=20;
        }
        sign=std::stoi(argv[3]);
        depth=std::stoi(argv[4]);
        steps=std::stoi(argv[5]);
        digits=std::stoi(argv[6]);
        back=std::stoi(argv[7]);
        assert((sign==1 || sign==-1) && 1<=depth && depth<=maxTree);
        assert(depth<=steps && steps<=maxSteps && 0<=digits && digits<=maxK);
        assert(0<=back && back<=72);
    }
    setup();
    Count result;
    result.search({B,(625*B-1)/343,B,0,0,0},workers>1);
    if (workers>1) {
        std::atomic<size_t> cursor{0}, finished{0};
        std::vector<Count> counts(workers);
        std::vector<std::thread> pool;
        for (auto& count:counts) pool.emplace_back([&count,&cursor,&finished]{
            for (;;) {
                size_t i=cursor.fetch_add(1);
                if (i>=frontier.size()) return;
                count.search(frontier[i]);
                size_t done=++finished;
                if (done%256==0 || done==frontier.size())
                    std::cerr << done << "/" << frontier.size() << " subtrees completed\n";
            }
        });
        for (auto& t:pool) t.join();
        assert(finished==frontier.size());
        for (auto& count:counts) result.add(count);
    }
    std::cout << "nodes " << narrow(result.nodes) << " singletons " << narrow(result.direct)
              << " max odds " << result.longest << " unresolved " << narrow(result.open) << '\n';
    return result.open ? 1 : 0;
}

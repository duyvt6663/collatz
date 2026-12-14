// Independent +1 search. Input is produced by check.py using arbitrary precision.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled
#endif

using U = uint64_t;
using Wide = __uint128_t;
constexpr int limit = 1024;
int last[limit+1];  // floor(log2(3^a)), exactly
int depth, horizon; // horizon = 0 means no duration bound
U cap, target[2], oddpart[2];
int twos[2];
struct Hit { U y, x; int n, a; };
struct Class { U residue, image, scale; int odds; };
std::vector<Class> frontier;
struct Stats {
    U starts = 0, runs = 0;
    int last_step = 0;
    std::vector<Hit> hits;
};

// For a chosen word, 2^n T^n(y) = p*y + b. Odd appends 3*b + 2^n.
// inv is the inverse of p modulo 2^64. Unsigned wrap here is deliberate.
void words(int n, int a, U p, U b, U inv, Stats& early) {
    const U den = U(1) << n;
    if (n && p <= den) return;
    for (U x : target) {
        Wide total = Wide(x)*den;
        if (total > b && (total-b)%p == 0 && (total-b)/p <= cap)
            early.hits.push_back({U((total-b)/p), x, n, a});
    }
    if (n == depth) {
        U r = (-b*inv) & (den-1);
        Wide numerator = Wide(p)*r + b;
        assert(r && numerator%den == 0 && (numerator >> n) < (Wide(1)<<64));
        frontier.push_back({r, U(numerator >> n), p, a});
        return;
    }
    words(n+1, a, p, b, inv, early);
    constexpr U third = U(-1)/3*2 + 1;
    static_assert(3*third == 1);
    words(n+1, a+1, 3*p, 3*b+den, inv*third, early);
}

int valuation(Wide q) {
    assert(q);
    return U(q) ? __builtin_ctzll(U(q)) : 64 + __builtin_ctzll(U(q >> 64));
}

// Consume a run of divisions by 2, including the first division of 3x+1
// when x is odd. Every output in the run has the same odd part.
void finish(U y, Wide x, int a, Stats& s) {
    int n = depth;
    ++s.starts;
    while (!horizon || n < horizon) {
        assert(x && x < (Wide(1)<<126) && a < limit);
        ++s.runs;
        if (x & 1) {
            x = 3*x + 1;
            ++a;
        }
        int d = valuation(x);
        x >>= d;
        int room = last[a] - n;
        if (horizon) room = std::min(room, horizon-n);
        for (int i=0; i<2; ++i) {
            if (x == oddpart[i]) {
                int delta = d - twos[i];
                if (delta >= 1 && delta <= room)
                    s.hits.push_back({y, target[i], n+delta, a});
            }
        }
        if (room < d) {
            n += room + 1; // first failing step, or one beyond a test horizon
            if (horizon) n = std::min(n, horizon);
            break;
        }
        n += d;
    }
    s.last_step = std::max(s.last_step, n);
}

void scan(int id, int count, Stats& s) {
    for (size_t i=id; i<frontier.size(); i+=count) {
        const auto& c = frontier[i];
        for (U y=c.residue; y<=cap; y+=U(1)<<depth) {
            Wide x = c.image + Wide(y>>depth)*c.scale;
            finish(y, x, c.odds, s);
        }
    }
}

int main() {
    for (int& v : last) std::cin >> v;
    std::cin >> depth >> horizon >> cap >> target[0] >> target[1];
    assert(std::cin && depth>=1 && depth<=27 && (!horizon || horizon>=depth));
    assert(cap && cap < (U(1)<<37) && target[0] != target[1]);
    for (int i=0; i<2; ++i) {
        assert(target[i]);
        twos[i] = valuation(target[i]);
        oddpart[i] = target[i] >> twos[i];
    }
    Stats total;
    frontier.reserve(depth==27 ? 2000000 : 0);
    words(0, 0, 1, 0, 1, total);
    int count = depth>=20 ? 8 : 1;
    std::vector<Stats> stats(count);
    std::vector<std::thread> threads;
    for (int id=1; id<count; ++id)
        threads.emplace_back(scan, id, count, std::ref(stats[id]));
    scan(0, count, stats[0]);
    for (auto& t : threads) t.join();
    for (auto& s : stats) {
        total.starts += s.starts;
        total.runs += s.runs;
        total.last_step = std::max(total.last_step, s.last_step);
        total.hits.insert(total.hits.end(), s.hits.begin(), s.hits.end());
    }
    std::cout << "classes starts runs max_step hits\n"
              << frontier.size() << ' ' << total.starts << ' ' << total.runs << ' '
              << total.last_step << ' ' << total.hits.size() << '\n';
    for (auto h : total.hits)
        std::cout << h.y << ' ' << h.x << ' ' << h.n << ' ' << h.a << '\n';
}

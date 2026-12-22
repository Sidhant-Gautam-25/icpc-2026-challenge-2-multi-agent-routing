#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef unsigned long long ull;
static vector<char> inputBuffer;
namespace fb {
typedef bitset<512> TaskBits;
static chrono::steady_clock::time_point T0;
static inline double elapsed() { return chrono::duration<double>(chrono::steady_clock::now() - T0).count(); }
static vector<char> buf;
static size_t bp = 0;
static inline void skipSpace() {
while (bp < buf.size() && isspace((unsigned char)buf[bp])) ++bp;
}
static ll readInt() {
skipSpace();
ll v = 0;
while (bp < buf.size() && isdigit((unsigned char)buf[bp])) v = v * 10 + (buf[bp++] - '0');
if (bp < buf.size() && buf[bp] == '.') {
++bp;
while (bp < buf.size() && isdigit((unsigned char)buf[bp])) ++bp;
}
return v;
}
static ll readFixed() {
skipSpace();
ll ip = 0;
while (bp < buf.size() && isdigit((unsigned char)buf[bp])) ip = ip * 10 + (buf[bp++] - '0');
ll fr = 0;
int nd = 0;
if (bp < buf.size() && buf[bp] == '.') {
++bp;
while (bp < buf.size() && isdigit((unsigned char)buf[bp])) {
if (nd < 3) {
fr = fr * 10 + (buf[bp] - '0');
++nd;
}
++bp;
}
}
while (nd < 3) {
fr *= 10;
++nd;
}
return ip * 1000 + fr;
}
static int N, M;
static ll L0, Bud;
static vector<ll> Qt, O, W, PO;
static vector<int> Sm, Rm;
static vector<pair<int, int>> edges;
static vector<vector<int>> succ, predl;
static vector<int> lo0, hi0, lo, hi;
static vector<TaskBits> anc, des;
static vector<int> topo;
static ll Qsum = 0, C0 = 0;
static vector<int> smithRank;
static vector<ll> D;
static vector<ll> rowDiff0;
static ll rootL;
static mt19937_64 rng(12345);
static long long dpBad = 0;
static inline int successorValue(int a, int b) { return (a < 0 || b < 0) ? 0 : Sm[a * N + b]; }
static inline int successorRisk(int a, int b) { return (a < 0 || b < 0) ? 0 : Rm[a * N + b]; }
struct Evaluation {
bool structural = false;
ll C = 0, G = 0, E = 0;
};
static Evaluation evaluateOrder(const vector<int> &p) {
Evaluation e;
if ((int)p.size() != N) return e;
vector<int> pos(N, -1);
for (int k = 0; k < N; ++k) {
int a = p[k];
if (a < 0 || a >= N || pos[a] != -1) return e;
if (k < lo0[a] || k > hi0[a]) return e;
pos[a] = k;
}
for (auto &ed : edges)
if (pos[ed.first] >= pos[ed.second]) return e;
ll ctx = L0, c = 0, g = 0, r = 0;
for (int k = 0; k < N; ++k) {
int a = p[k];
c += W[a] * ctx + PO[a] * O[a];
ctx += O[a];
if (k + 1 < N) {
g += successorValue(a, p[k + 1]);
r += successorRisk(a, p[k + 1]);
}
}
e.structural = true;
e.C = c;
e.G = g;
e.E = r;
return e;
}
static inline pair<int, double> constructionScore(ll G, ll C, ll E) {
ll H = Qsum + G;
double v = -(double)C / (double)Bud - 0.002 * (double)E / 1000.0;
if (H > 0) return {1, log((double)H) + v};
return {0, v};
}
static double scorePoints(ll G, ll C, ll E) {
long double U = (long double)Qsum / 1000.0L + 100.0L * (N - 1);
long double q = U == 0 ? 1 : ((long double)(Qsum + G) / 1000.0L) / U;
return (double)(100.0L * q * expl(-(long double)C / Bud) * expl(-0.002L * E / 1000.0L));
}
struct CandidateRecord {
bool has = false;
vector<int> p;
ll C = 0, G = 0, E = 0;
};
static CandidateRecord best, cheapest;
static double firstFeasibleT = -1;
static string firstFeasibleSrc = "none";
static bool considerOrder(const vector<int> &p, const char *src) {
Evaluation e = evaluateOrder(p);
if (!e.structural) return false;
if (!cheapest.has || e.C < cheapest.C) {
cheapest.has = true;
cheapest.p = p;
cheapest.C = e.C;
cheapest.G = e.G;
cheapest.E = e.E;
}
if (e.C > Bud) return false;
if (firstFeasibleT < 0) {
firstFeasibleT = elapsed();
firstFeasibleSrc = src;
}
if (!best.has || constructionScore(e.G, e.C, e.E) > constructionScore(best.G, best.C, best.E)) {
best.has = true;
best.p = p;
best.C = e.C;
best.G = e.G;
best.E = e.E;
return true;
}
return false;
}
static bool buildPrecedence() {
succ.assign(N, {});
predl.assign(N, {});
vector<int> indeg(N, 0);
for (auto &e : edges) {
succ[e.first].push_back(e.second);
predl[e.second].push_back(e.first);
indeg[e.second]++;
}
topo.clear();
vector<int> st;
for (int i = 0; i < N; ++i)
if (!indeg[i]) st.push_back(i);
while (!st.empty()) {
int u = st.back();
st.pop_back();
topo.push_back(u);
for (int v : succ[u])
if (--indeg[v] == 0) st.push_back(v);
}
if ((int)topo.size() != N) return false;
anc.assign(N, TaskBits());
des.assign(N, TaskBits());
for (int u : topo)
for (int v : succ[u]) {
anc[v] |= anc[u];
anc[v][u] = 1;
}
for (int t = N - 1; t >= 0; --t) {
int u = topo[t];
for (int v : succ[u]) {
des[u] |= des[v];
des[u][v] = 1;
}
}
lo = lo0;
hi = hi0;
for (int it = 0; it < 4 * N + 4; ++it) {
bool ch = false;
for (int u : topo) {
int c = (int)anc[u].count();
if (lo[u] < c) {
lo[u] = c;
ch = true;
}
for (int v : succ[u])
if (lo[v] < lo[u] + 1) {
lo[v] = lo[u] + 1;
ch = true;
}
}
for (int t = N - 1; t >= 0; --t) {
int u = topo[t];
int c = (int)des[u].count();
if (hi[u] > N - 1 - c) {
hi[u] = N - 1 - c;
ch = true;
}
for (int v : succ[u])
if (hi[u] > hi[v] - 1) {
hi[u] = hi[v] - 1;
ch = true;
}
}
if (!ch) break;
}
for (int i = 0; i < N; ++i)
if (lo[i] > hi[i]) return false;
return true;
}
static inline bool compareRatio(int a, int b) {
ll x = O[a] * W[b], y = O[b] * W[a];
if (x != y) return x < y;
return a < b;
}
static void buildBounds() {
C0 = 0;
for (int i = 0; i < N; ++i) C0 += L0 * W[i] + PO[i] * O[i];
D.assign((size_t)N * N, 0);
rowDiff0.assign(N, 0);
rootL = C0;
for (int i = 0; i < N; ++i)
for (int j = i + 1; j < N; ++j) {
ll ij = O[i] * W[j], ji = O[j] * W[i];
bool fij = des[i][j] || hi[i] < lo[j];
bool fji = des[j][i] || hi[j] < lo[i];
ll base = fij ? ij : (fji ? ji : min(ij, ji));
rootL += base;
D[(size_t)i * N + j] = ij - base;
D[(size_t)j * N + i] = ji - base;
}
for (int i = 0; i < N; ++i) {
ll s = 0;
for (int j = 0; j < N; ++j)
if (j != i) s += D[(size_t)i * N + j];
rowDiff0[i] = s;
}
}
static bool completeEDF(const vector<int> &prefix, vector<int> *out, int tie, double deadline = 1e18) {
static vector<int> indeg, placed;
static vector<vector<int>> bucket;
if (elapsed() >= deadline) return false;
indeg.assign(N, 0);
placed.assign(N, 0);
if ((int)bucket.size() != N + 1) bucket.assign(N + 1, {});
for (auto &b : bucket) b.clear();
for (int x : prefix) placed[x] = 1;
size_t scanned = 0;
for (auto &e : edges) {
if (((++scanned) & 255) == 0 && elapsed() >= deadline) return false;
if (!placed[e.first]) indeg[e.second]++;
}
int k = (int)prefix.size();
typedef pair<ll, int> QueueEntry;
priority_queue<QueueEntry, vector<QueueEntry>, greater<QueueEntry>> pq;
auto key = [&](int x) -> ll { return (ll)hi[x] * 1024 + (tie ? smithRank[x] : x); };
auto unlock = [&](int x) {
if (lo[x] <= k) pq.push({key(x), x});
else
bucket[lo[x]].push_back(x);
};
for (int i = 0; i < N; ++i) {
if (!placed[i] && indeg[i] == 0) unlock(i);
}
if (out) {
*out = prefix;
out->reserve(N);
}
for (; k < N; ++k) {
if (elapsed() >= deadline) return false;
for (int x : bucket[k]) pq.push({key(x), x});
bucket[k].clear();
if (pq.empty()) return false;
int x = pq.top().second;
pq.pop();
if (hi[x] < k) return false;
if (out) out->push_back(x);
for (int v : succ[x]) {
if (--indeg[v] == 0) {
if (lo[v] <= k + 1) pq.push({key(v), v});
else
bucket[lo[v]].push_back(v);
}
}
}
return true;
}
static int filterSlack(const TaskBits &placed, int k, vector<int> &cnt) {
cnt.assign(N, 0);
for (int i = 0; i < N; ++i)
if (!placed[i]) {
if (hi[i] < k) return -1;
cnt[hi[i]]++;
}
int cum = 0, dstar = N;
for (int d = k; d < N; ++d) {
cum += cnt[d];
int sl = d - k + 1 - cum;
if (sl < 0) return -1;
if (sl == 0 && dstar == N) dstar = d;
}
return dstar;
}
static bool greedyOrder(int variant, bool prune, vector<int> &out, double noise, double deadline) {
vector<int> seq;
seq.reserve(N);
TaskBits placed;
vector<ll> rd = rowDiff0;
ll L = rootL;
vector<int> cnt;
ll G = 0;
vector<pair<double, int>> cand;
for (int k = 0; k < N; ++k) {
if (elapsed() >= deadline) return false;
int dstar = filterSlack(placed, k, cnt);
if (dstar < 0) return false;
cand.clear();
int minHi = INT_MAX;
for (int x = 0; x < N; ++x) {
if (placed[x] || lo[x] > k) continue;
if ((anc[x] & placed) != anc[x]) continue;
minHi = min(minHi, hi[x]);
if (hi[x] > dstar) continue;
double kk = (double)rd[x];
if (variant == 1) {
int prev = seq.empty() ? -1 : seq.back();
double H = max(1.0, (double)(Qsum + G) + 50000.0 * (N - 1 - k));
kk = (double)rd[x] / (double)Bud - (double)successorValue(prev, x) / H + 0.002 * successorRisk(prev, x) / 1000.0;
} else if (variant == 2) {
uniform_real_distribution<double> U(1.0 - noise, 1.0 + noise);
kk = (double)rd[x] * U(rng);
}
cand.push_back({kk, x});
}
sort(cand.begin(), cand.end(), [&](const pair<double, int> &a, const pair<double, int> &b) {
if (a.first != b.first) return a.first < b.first;
if (hi[a.second] != hi[b.second]) return hi[a.second] < hi[b.second];
return a.second < b.second;
});
int chosen = -1;
for (auto &c : cand) {
if (elapsed() >= deadline) return false;
int x = c.second;
if (prune && L + rd[x] > Bud) continue;
if (hi[x] != minHi) {
seq.push_back(x);
bool ok = completeEDF(seq, nullptr, 0, deadline);
seq.pop_back();
if (!ok) continue;
}
chosen = x;
break;
}
if (chosen < 0) {
vector<int> full;
if (completeEDF(seq, &full, 1, deadline)) considerOrder(full, "greedy-edf-tail");
return false;
}
int x = chosen;
if (!seq.empty()) G += successorValue(seq.back(), x);
L += rd[x];
seq.push_back(x);
placed[x] = 1;
const ll *col = &D[0];
for (int y = 0; y < N; ++y)
if (!placed[y]) rd[y] -= col[(size_t)y * N + x];
}
out = seq;
return true;
}
static bool closureOrder(bool prune, vector<int> &out, double noise, double deadline = 1e18) {
vector<int> seq;
seq.reserve(N);
TaskBits placed, target;
vector<ll> rd = rowDiff0;
ll L = rootL;
vector<int> cnt;
vector<pair<ll, int>> cand;
vector<int> ext;
uniform_real_distribution<double> U(1.0 - noise, 1.0 + noise);
for (int k = 0; k < N; ++k) {
if (elapsed() >= deadline) return false;
int dstar = filterSlack(placed, k, cnt);
if (dstar < 0) return false;
if ((target & ~placed).none()) {
TaskBits unpl = ~placed;
ll bo = -1, bw = 1;
TaskBits bestA;
for (int v = 0; v < N; ++v) {
if (placed[v]) continue;
TaskBits A = anc[v] & unpl;
A[v] = 1;
ll ao = 0, aw = 0;
for (int y = A._Find_first(); y < N; y = A._Find_next(y)) {
ao += O[y];
aw += W[y];
}
ext.clear();
for (int y = A._Find_first(); y < N; y = A._Find_next(y))
for (int c : succ[y])
if (!placed[c] && !A[c] && (anc[c] & unpl & ~A).none()) ext.push_back(c);
sort(ext.begin(), ext.end());
ext.erase(unique(ext.begin(), ext.end()), ext.end());
sort(ext.begin(), ext.end(), compareRatio);
for (int y : ext)
if (O[y] * aw < ao * W[y]) {
A[y] = 1;
ao += O[y];
aw += W[y];
}
if (noise > 0) ao = (ll)(ao * U(rng));
if (bo < 0 || ao * bw < bo * aw) {
bo = ao;
bw = aw;
bestA = A;
}
}
target = bestA;
}
cand.clear();
int minHi = INT_MAX;
for (int x = 0; x < N; ++x) {
if (placed[x] || lo[x] > k) continue;
if ((anc[x] & placed) != anc[x]) continue;
minHi = min(minHi, hi[x]);
if (hi[x] > dstar) continue;
ll key = target[x] ? (ll)smithRank[x] - (ll)4e18 : rd[x];
cand.push_back({key, x});
}
sort(cand.begin(), cand.end());
int chosen = -1;
for (auto &c : cand) {
int x = c.second;
if (prune && L + rd[x] > Bud) continue;
if (hi[x] != minHi) {
seq.push_back(x);
bool ok = completeEDF(seq, nullptr, 0, deadline);
seq.pop_back();
if (!ok) continue;
}
chosen = x;
break;
}
if (chosen < 0) {
vector<int> full;
if (completeEDF(seq, &full, 1, deadline)) considerOrder(full, "closure-edf-tail");
return false;
}
int x = chosen;
L += rd[x];
seq.push_back(x);
placed[x] = 1;
for (int y = 0; y < N; ++y)
if (!placed[y]) rd[y] -= D[(size_t)y * N + x];
}
out = seq;
return true;
}
struct ConstructiveState {
vector<int> p, pos;
ll C = 0, G = 0, E = 0;
void load(const vector<int> &q) {
p = q;
pos.assign(N, 0);
for (int k = 0; k < N; ++k) pos[p[k]] = k;
Evaluation e = evaluateOrder(p);
C = e.C;
G = e.G;
E = e.E;
}
};
static inline void computeBlockGainDelta(const ConstructiveState &s, int i, int j, int k, ll &dG, ll &dE) {
int p = i > 0 ? s.p[i - 1] : -1, q = k + 1 < N ? s.p[k + 1] : -1;
int a0 = s.p[i], ae = s.p[j], b0 = s.p[j + 1], be = s.p[k];
dG = (ll)successorValue(p, b0) + successorValue(be, a0) + successorValue(ae, q) - successorValue(p, a0) - successorValue(ae, b0) -
successorValue(be, q);
dE = (ll)successorRisk(p, b0) + successorRisk(be, a0) + successorRisk(ae, q) - successorRisk(p, a0) - successorRisk(ae, b0) -
successorRisk(be, q);
}
static inline void rotateBlock(ConstructiveState &s, int i, int j, int k, ll dC, ll dG, ll dE) {
rotate(s.p.begin() + i, s.p.begin() + j + 1, s.p.begin() + k + 1);
for (int t = i; t <= k; ++t) s.pos[s.p[t]] = t;
s.C += dC;
s.G += dG;
s.E += dE;
}
static inline double constructionDelta(ll H, ll dG, ll dC, ll dE) {
double v = -(double)dC / (double)Bud - 0.002 * (double)dE / 1000.0;
ll H2 = H + dG;
if (H > 0 && H2 > 0) return log1p((double)dG / (double)H) + v;
if (H == 0 && H2 > 0) return 1e18;
if (H > 0 && H2 == 0) return -1e18;
return v;
}
template <class F> static void sweepBlock(const ConstructiveState &s, int a, int L, int maxDist, int dir, F &&cb) {
int e = a + L - 1;
if (e >= N) return;
ll OA = 0, WA = 0;
TaskBits dA, aA;
int slackR = INT_MAX, slackL = INT_MAX;
for (int t = a; t <= e; ++t) {
int x = s.p[t];
OA += O[x];
WA += W[x];
slackR = min(slackR, hi[x] - t);
slackL = min(slackL, t - lo[x]);
}
if (dir >= 0) {
for (int t = a; t <= e; ++t) dA |= des[s.p[t]];
ll OB = 0, WB = 0;
for (int k = e + 1, d = 1; k < N && d <= maxDist; ++k, ++d) {
int b = s.p[k];
if (dA[b] || k - L < lo[b] || d > slackR) break;
OB += O[b];
WB += W[b];
if (!cb(a, e, k, OB * WA - OA * WB)) return;
}
}
if (dir <= 0) {
for (int t = a; t <= e; ++t) aA |= anc[s.p[t]];
ll OB = 0, WB = 0;
for (int t = a - 1, d = 1; t >= 0 && d <= maxDist; --t, ++d) {
int b = s.p[t];
if (aA[b] || t + L > hi[b] || d > slackL) break;
OB += O[b];
WB += W[b];
if (!cb(t, a - 1, e, OA * WB - OB * WA)) return;
}
}
}
template <class F> static void sweepSwap(const ConstructiveState &s, int a, int maxDist, F &&cb) {
int x = s.p[a];
if (a < lo[x]) return;
TaskBits seg;
seg[x] = 1;
ll OM = 0, WM = 0;
for (int b = a + 1, d = 1; b < N && d <= maxDist; ++b, ++d) {
int y = s.p[b];
if (des[x][y]) break;
if (b <= hi[x] && lo[y] <= a && (anc[y] & seg).none()) {
ll dC = O[y] * WM + OM * W[x] + O[y] * W[x] - O[x] * WM - OM * W[y] - O[x] * W[y];
if (!cb(a, b, dC)) return;
}
if (b > hi[x]) break;
seg[y] = 1;
OM += O[y];
WM += W[y];
}
}
static inline void computeSwapGainDelta(const ConstructiveState &s, int a, int b, ll &dG, ll &dE) {
int x = s.p[a], y = s.p[b];
int pa = a > 0 ? s.p[a - 1] : -1, na = s.p[a + 1];
int pb = s.p[b - 1], nb = b + 1 < N ? s.p[b + 1] : -1;
if (b == a + 1) {
dG = (ll)successorValue(pa, y) + successorValue(y, x) + successorValue(x, nb) - successorValue(pa, x) - successorValue(x, y) -
successorValue(y, nb);
dE = (ll)successorRisk(pa, y) + successorRisk(y, x) + successorRisk(x, nb) - successorRisk(pa, x) - successorRisk(x, y) -
successorRisk(y, nb);
} else {
dG = (ll)successorValue(pa, y) + successorValue(y, na) + successorValue(pb, x) + successorValue(x, nb) - successorValue(pa, x) -
successorValue(x, na) - successorValue(pb, y) - successorValue(y, nb);
dE = (ll)successorRisk(pa, y) + successorRisk(y, na) + successorRisk(pb, x) + successorRisk(x, nb) - successorRisk(pa, x) -
successorRisk(x, na) - successorRisk(pb, y) - successorRisk(y, nb);
}
}
static inline void applySwap(ConstructiveState &s, int a, int b, ll dC, ll dG, ll dE) {
swap(s.p[a], s.p[b]);
s.pos[s.p[a]] = a;
s.pos[s.p[b]] = b;
s.C += dC;
s.G += dG;
s.E += dE;
}
static bool descendCost(ConstructiveState &s, double deadline) {
bool any = false, improved = true;
while (improved && elapsed() < deadline) {
improved = false;
for (int a = 0; a < N && elapsed() < deadline; ++a) {
for (int L = 1; L <= 4 && a + L <= N; ++L) {
ll bestD = 0;
int bi = -1, bj = -1, bk = -1;
sweepBlock(s, a, L, N, 0, [&](int i, int j, int k, ll dC) {
if (dC < bestD) {
bestD = dC;
bi = i;
bj = j;
bk = k;
}
return true;
});
if (bi >= 0) {
ll dG, dE;
computeBlockGainDelta(s, bi, bj, bk, dG, dE);
rotateBlock(s, bi, bj, bk, bestD, dG, dE);
improved = any = true;
}
}
ll bestD = 0;
int bb = -1;
sweepSwap(s, a, N, [&](int, int b, ll dC) {
if (dC < bestD) {
bestD = dC;
bb = b;
}
return true;
});
if (bb >= 0) {
ll dG, dE;
computeSwapGainDelta(s, a, bb, dG, dE);
applySwap(s, a, bb, bestD, dG, dE);
improved = any = true;
}
}
}
return any;
}
static bool windowDP(ConstructiveState &s, int st, int b) {
if (st + b > N) b = N - st;
if (b < 2) return false;
vector<int> A(s.p.begin() + st, s.p.begin() + st + b);
vector<int> pm(b, 0);
for (int x = 0; x < b; ++x)
for (int y = 0; y < b; ++y)
if (anc[A[x]][A[y]]) pm[x] |= 1 << y;
int F = 1 << b;
vector<ll> Dp(F, LLONG_MAX), osum(F, 0);
vector<signed char> par(F, -1);
for (int m = 1; m < F; ++m) {
int lb = __builtin_ctz(m);
osum[m] = osum[m & (m - 1)] + O[A[lb]];
}
Dp[0] = 0;
for (int m = 0; m < F; ++m) {
if (Dp[m] == LLONG_MAX) continue;
int slot = st + __builtin_popcount(m);
for (int x = 0; x < b; ++x) {
if (m >> x & 1) continue;
if ((pm[x] & m) != pm[x]) continue;
int ag = A[x];
if (slot < lo[ag] || slot > hi[ag]) continue;
ll v = Dp[m] + osum[m] * W[ag];
int nm = m | 1 << x;
if (v < Dp[nm]) {
Dp[nm] = v;
par[nm] = (signed char)x;
}
}
}
ll cur = 0, oacc = 0;
for (int x = 0; x < b; ++x) {
cur += oacc * W[A[x]];
oacc += O[A[x]];
}
if (Dp[F - 1] >= cur) return false;
vector<int> nw(b);
int m = F - 1;
for (int t = b - 1; t >= 0; --t) {
int x = par[m];
nw[t] = A[x];
m ^= 1 << x;
}
vector<int> save = s.p;
ll oldC = s.C;
for (int t = 0; t < b; ++t) s.p[st + t] = nw[t];
s.load(s.p);
if (!evaluateOrder(s.p).structural || s.C - oldC != Dp[F - 1] - cur) {
++dpBad;
s.load(save);
return false;
}
return true;
}
static bool slotDP(ConstructiveState &s, vector<int> slots) {
sort(slots.begin(), slots.end());
slots.erase(unique(slots.begin(), slots.end()), slots.end());
int b = slots.size();
if (b < 2 || b > 16) return false;
vector<int> A(b);
vector<char> sel(N, 0);
for (int t = 0; t < b; ++t) {
A[t] = s.p[slots[t]];
sel[slots[t]] = 1;
}
vector<ll> ob(b), wa(b);
{
ll acc = 0;
int t = 0;
for (int q = 0; q < N && t < b; ++q) {
if (q == slots[t]) {
ob[t++] = acc;
} else
acc += O[s.p[q]];
}
acc = 0;
t = b - 1;
for (int q = N - 1; q >= 0 && t >= 0; --q) {
if (q == slots[t]) {
wa[t--] = acc;
} else
acc += W[s.p[q]];
}
}
vector<int> mxA(b, -1), mnD(b, N);
vector<int> pm(b, 0);
for (int x = 0; x < b; ++x) {
int ax = A[x];
for (int y = 0; y < b; ++y)
if (anc[ax][A[y]]) pm[x] |= 1 << y;
for (int u : predl[ax])
if (!sel[s.pos[u]]) mxA[x] = max(mxA[x], s.pos[u]);
for (int v : succ[ax])
if (!sel[s.pos[v]]) mnD[x] = min(mnD[x], s.pos[v]);
}
int F = 1 << b;
vector<ll> Dp(F, LLONG_MAX), osum(F, 0);
vector<signed char> par(F, -1);
for (int m = 1; m < F; ++m) {
int lb = __builtin_ctz(m);
osum[m] = osum[m & (m - 1)] + O[A[lb]];
}
Dp[0] = 0;
for (int m = 0; m < F; ++m) {
if (Dp[m] == LLONG_MAX) continue;
int t = __builtin_popcount(m);
if (t >= b) continue;
int slot = slots[t];
for (int x = 0; x < b; ++x) {
if (m >> x & 1) continue;
if ((pm[x] & m) != pm[x]) continue;
int ag = A[x];
if (slot < lo[ag] || slot > hi[ag] || slot <= mxA[x] || slot >= mnD[x]) continue;
ll v = Dp[m] + osum[m] * W[ag] + W[ag] * ob[t] + O[ag] * wa[t];
int nm = m | 1 << x;
if (v < Dp[nm]) {
Dp[nm] = v;
par[nm] = (signed char)x;
}
}
}
ll cur = 0, oacc = 0;
for (int t = 0; t < b; ++t) {
int ag = A[t];
cur += oacc * W[ag] + W[ag] * ob[t] + O[ag] * wa[t];
oacc += O[ag];
}
if (Dp[F - 1] >= cur) return false;
vector<int> nw(b);
int m = F - 1;
for (int t = b - 1; t >= 0; --t) {
int x = par[m];
nw[t] = A[x];
m ^= 1 << x;
}
vector<int> save = s.p;
ll oldC = s.C;
for (int t = 0; t < b; ++t) s.p[slots[t]] = nw[t];
s.load(s.p);
if (!evaluateOrder(s.p).structural || s.C - oldC != Dp[F - 1] - cur) {
++dpBad;
s.load(save);
return false;
}
return true;
}
static bool randomSlots(ConstructiveState &s, int K) {
vector<int> slots;
int c1 = (int)(rng() % N), c2 = (int)(rng() % N);
bool two = rng() & 1;
auto collect = [&](int c, int want) {
for (int d = 0; d < N && want > 0; ++d) {
for (int sg = -1; sg <= 1; sg += 2) {
int t = c + sg * d;
if (d == 0 && sg == 1) continue;
if (t < 0 || t >= N || want <= 0) continue;
int ag = s.p[t];
if (hi[ag] == lo[ag]) continue;
if (find(slots.begin(), slots.end(), t) != slots.end()) continue;
slots.push_back(t);
--want;
}
}
};
if (two) {
collect(c1, K / 2);
collect(c2, K - K / 2);
} else
collect(c1, K);
return slotDP(s, slots);
}
static void repairCost(ConstructiveState &s, double deadline) {
for (int round = 0; round < 50 && elapsed() < deadline; ++round) {
bool imp = descendCost(s, deadline);
int b = N <= 12 ? N : 12;
for (int st = 0; st + 1 < N && elapsed() < deadline; st += max(1, b / 2))
if (windowDP(s, st, b)) imp = true;
if (s.C > Bud) {
int K = min(N, 13), fails = 0, maxFails = min(2 * N, 64);
for (int t = 0; t < 4 * N && fails < maxFails && s.C > Bud && elapsed() < deadline; ++t) {
if (randomSlots(s, K)) {
imp = true;
fails = 0;
} else
++fails;
}
}
considerOrder(s.p, "repair");
if (s.C <= Bud || !imp) break;
}
}
static bool randomMove(ConstructiveState &s, int maxDist) {
int L = 1 + (int)(rng() % 3);
if (L > N) L = N;
int a = (int)(rng() % (N - L + 1));
int dir = (rng() & 1) ? 1 : -1;
int target = 1 + (int)(rng() % maxDist);
int fi = -1, fj = -1, fk = -1;
ll fc = 0;
int cnt = 0;
sweepBlock(s, a, L, target, dir, [&](int i, int j, int k, ll dC) {
fi = i;
fj = j;
fk = k;
fc = dC;
++cnt;
return true;
});
if (fi < 0) return false;
ll dG, dE;
computeBlockGainDelta(s, fi, fj, fk, dG, dE);
rotateBlock(s, fi, fj, fk, fc, dG, dE);
return true;
}
static bool exactSmall(double deadline) {
bool complete = true;
unsigned long long visited = 0;
vector<int> seq;
TaskBits placed;
vector<ll> rd = rowDiff0;
ll L = rootL;
function<void(void)> rec = [&]() {
if (!complete) return;
if (((++visited & 255) == 0) && elapsed() >= deadline) { complete = false; return; }
int k = seq.size();
if (k == N) {
considerOrder(seq, "exact");
return;
}
for (int x = 0; x < N; ++x) {
if (placed[x] || k < lo[x] || k > hi[x] || (anc[x] & placed) != anc[x]) continue;
if (L + rd[x] > Bud) continue;
ll Ls = L;
L += rd[x];
placed[x] = 1;
seq.push_back(x);
for (int y = 0; y < N; ++y)
if (!placed[y]) rd[y] -= D[(size_t)y * N + x];
rec();
for (int y = 0; y < N; ++y)
if (!placed[y]) rd[y] += D[(size_t)y * N + x];
seq.pop_back();
placed[x] = 0;
L = Ls;
if (!complete) return;
}
};
rec();
return complete;
}
struct ConstructionResult {
bool exact = false, hasBest = false, hasCheap = false;
vector<int> best, cheap;
double tFirst = -1;
string src;
};
static ConstructionResult construct(chrono::steady_clock::time_point start, double cutoff) {
ConstructionResult res;
T0 = start;
buf = inputBuffer;
bp = 0;
if (const char *e = getenv("MERGED_SEED")) rng.seed(strtoull(e, nullptr, 10));
N = (int)readInt();
L0 = readInt();
Bud = readInt();
Qt.resize(N);
O.resize(N);
W.resize(N);
PO.resize(N);
for (int i = 0; i < N; ++i) {
Qt[i] = readFixed();
O[i] = readInt();
W[i] = readInt();
PO[i] = readInt();
Qsum += Qt[i];
}
Sm.assign((size_t)N * N, 0);
Rm.assign((size_t)N * N, 0);
for (size_t t = 0; t < (size_t)N * N; ++t) Sm[t] = (int)readFixed();
for (size_t t = 0; t < (size_t)N * N; ++t) Rm[t] = (int)readFixed();
M = (int)readInt();
edges.resize(M);
for (auto &e : edges) {
e.first = (int)readInt() - 1;
e.second = (int)readInt() - 1;
}
lo0.resize(N);
hi0.resize(N);
for (int i = 0; i < N; ++i) {
lo0[i] = (int)readInt() - 1;
hi0[i] = (int)readInt() - 1;
}
vector<char>().swap(buf);
if (!buildPrecedence()) {
if (getenv("SB_LOG") || getenv("MERGED_LOG")) fprintf(stderr, "SB structure_infeasible\n");
return res;
}
smithRank.assign(N, 0);
{
vector<int> ord(N);
iota(ord.begin(), ord.end(), 0);
sort(ord.begin(), ord.end(), compareRatio);
for (int r = 0; r < N; ++r) smithRank[ord[r]] = r;
considerOrder(ord, "smith");
}
buildBounds();
auto finish = [&]() {
if (best.has) {
res.hasBest = true;
res.best = best.p;
}
if (cheapest.has) {
res.hasCheap = true;
res.cheap = cheapest.p;
}
res.tFirst = firstFeasibleT;
res.src = firstFeasibleSrc;
return res;
};
if (elapsed() >= cutoff) return finish();
if (N <= 9 && !getenv("SB_NOEXACT")) {
bool completed = exactSmall(cutoff);
if (completed && best.has) {
res.exact = true;
return finish();
}
}
vector<int> edf;
if (completeEDF({}, &edf, 0, cutoff)) considerOrder(edf, "edf");
vector<int> g;
{
vector<int> e2;
if (elapsed() < cutoff && completeEDF({}, &e2, 1, cutoff)) considerOrder(e2, "edf-smith");
if (elapsed() < cutoff && greedyOrder(0, true, g, 0, cutoff)) considerOrder(g, "greedy");
if (elapsed() < cutoff && greedyOrder(1, true, g, 0, cutoff)) considerOrder(g, "greedy-score");
if (!best.has && elapsed() < cutoff && greedyOrder(0, false, g, 0, cutoff)) considerOrder(g, "greedy-noprune");
}
if (!best.has && cheapest.has) {
ConstructiveState s;
s.load(cheapest.p);
repairCost(s, cutoff);
}
if (!best.has || elapsed() < cutoff * 0.2) {
if (closureOrder(true, g, 0, cutoff)) considerOrder(g, "closure");
else if (closureOrder(false, g, 0, cutoff))
considerOrder(g, "closure-noprune");
}
int ilsRound = 0;
while (!best.has && elapsed() < cutoff && cheapest.has) {
ConstructiveState t;
t.load(cheapest.p);
int kicks = 2 + (int)(rng() % (3 + ilsRound % 6));
for (int q = 0; q < kicks; ++q) randomMove(t, 1 + (int)(rng() % max(1, N / 4)));
repairCost(t, cutoff);
++ilsRound;
if (!best.has && ilsRound % 50 == 0 && elapsed() < cutoff) {
vector<int> cg;
if (closureOrder(false, cg, 0.2, cutoff)) {
ConstructiveState u;
u.load(cg);
repairCost(u, cutoff);
}
}
}
return finish();
}
}
namespace an {
static const auto startTime = chrono::steady_clock::now();
static double elapsed() { return chrono::duration<double>(chrono::steady_clock::now() - startTime).count(); }
static const char *DEFAULT_MODE = "sa";
static const double DEFAULT_T1 = 0.01;
static int N;
static ll L0, B;
static vector<ll> Qk, O, W, Pout;
static ll Qsum;
static double inverseBudget;
static vector<int> Sm, Rm;
static vector<pair<int, int>> edges;
static vector<int> lo0, hi0, lo, hi;
static vector<vector<int>> preds, succs;
static vector<bitset<512>> anc, desc_;
static vector<int> topo;
static vector<char> buf;
static size_t bp = 0;
static bool readToken(const char *&s, size_t &len) {
while (bp < buf.size() && (unsigned char)buf[bp] <= ' ') bp++;
if (bp >= buf.size()) return false;
s = &buf[bp];
size_t st = bp;
while (bp < buf.size() && (unsigned char)buf[bp] > ' ') bp++;
len = bp - st;
return true;
}
static ll readInt() {
const char *s;
size_t len;
if (!readToken(s, len)) return 0;
ll v = 0;
bool neg = false;
size_t i = 0;
if (len && s[0] == '-') {
neg = true;
i = 1;
}
for (; i < len; i++) v = v * 10 + (s[i] - '0');
return neg ? -v : v;
}
static ll readMilli() {
const char *s;
size_t len;
if (!readToken(s, len)) return 0;
ll ip = 0, fp = 0;
int fd = 0;
size_t i = 0;
for (; i < len && s[i] != '.'; i++) ip = ip * 10 + (s[i] - '0');
if (i < len && s[i] == '.') {
for (i++; i < len; i++)
if (fd < 3) {
fp = fp * 10 + (s[i] - '0');
fd++;
}
}
while (fd < 3) {
fp *= 10;
fd++;
}
return ip * 1000 + fp;
}
static inline int successorValue(int u, int v) { return (u < 0 || v < 0) ? 0 : Sm[u * N + v]; }
static inline int successorRisk(int u, int v) { return (u < 0 || v < 0) ? 0 : Rm[u * N + v]; }
struct Evaluation {
bool structOk;
ll cost, G, E;
const char *why;
};
static Evaluation evaluateOrder(const vector<int> &ord) {
Evaluation e{false, 0, 0, 0, ""};
if ((int)ord.size() != N) {
e.why = "size";
return e;
}
vector<int> p(N, -1);
for (int k = 0; k < N; k++) {
int a = ord[k];
if (a < 0 || a >= N) {
e.why = "range";
return e;
}
if (p[a] >= 0) {
e.why = "dup";
return e;
}
if (k + 1 < lo0[a] || k + 1 > hi0[a]) {
e.why = "window";
return e;
}
p[a] = k;
}
for (auto &ed : edges)
if (p[ed.first] >= p[ed.second]) {
e.why = "prec";
return e;
}
ll ctx = L0, c = 0, g = 0, r = 0;
for (int k = 0; k < N; k++) {
int a = ord[k];
c += W[a] * ctx + Pout[a] * O[a];
ctx += O[a];
if (k + 1 < N) {
g += Sm[a * N + ord[k + 1]];
r += Rm[a * N + ord[k + 1]];
}
}
e.structOk = true;
e.cost = c;
e.G = g;
e.E = r;
e.why = "ok";
return e;
}
struct ScoreKey {
int pos;
double v;
};
static inline ScoreKey annealingScore(ll G, ll C, ll E) {
ll H = Qsum + G;
double base = -(double)C / (double)B - 0.002 * (double)E / 1000.0;
if (H > 0) return {1, log((double)H) + base};
return {0, base};
}
static inline bool betterScore(const ScoreKey &a, const ScoreKey &b) {
if (a.pos != b.pos) return a.pos > b.pos;
return a.v > b.v;
}
static inline double scoreDelta(ll G, ll dG, ll dC, ll dE) {
ll H = Qsum + G, H2 = H + dG;
double rest = -(double)dC * inverseBudget - 0.002 * (double)dE / 1000.0;
if (H > 0 && H2 > 0) {
// Most proposed moves share the same current gain; cache the reciprocal.
static ll cachedH = -1;
static double inverseH = 0;
if (H != cachedH) { cachedH = H; inverseH = 1.0 / (double)H; }
double x=(double)dG * inverseH;
// For tiny ratios this fifth-order expansion differs from log1p by
// less than 2e-13; use the library function outside that range.
double lg = fabs(x)<0.01 ? x*(1.0+x*(-0.5+x*(1.0/3.0+x*(-0.25+x*0.2)))) : log1p(x);
return lg + rest;
}
if (H == 0 && H2 > 0) return INFINITY;
if (H > 0 && H2 == 0) return -INFINITY;
return rest;
}
static bool buildPrecedence() {
preds.assign(N, {});
succs.assign(N, {});
vector<int> indeg(N, 0);
for (auto &e : edges) {
succs[e.first].push_back(e.second);
preds[e.second].push_back(e.first);
indeg[e.second]++;
}
topo.clear();
vector<int> q;
for (int i = 0; i < N; i++)
if (!indeg[i]) q.push_back(i);
for (size_t h = 0; h < q.size(); h++) {
int u = q[h];
topo.push_back(u);
for (int v : succs[u])
if (--indeg[v] == 0) q.push_back(v);
}
if ((int)topo.size() != N) return false;
anc.assign(N, bitset<512>());
desc_.assign(N, bitset<512>());
for (int u : topo)
for (int p : preds[u]) {
anc[u] |= anc[p];
anc[u][p] = 1;
}
for (int i = N - 1; i >= 0; i--) {
int u = topo[i];
for (int s : succs[u]) {
desc_[u] |= desc_[s];
desc_[u][s] = 1;
}
}
lo = lo0;
hi = hi0;
for (int i = 0; i < N; i++) {
lo[i] = max(lo[i], (int)anc[i].count() + 1);
hi[i] = min(hi[i], N - (int)desc_[i].count());
}
for (int u : topo)
for (int p : preds[u]) lo[u] = max(lo[u], lo[p] + 1);
for (int i = N - 1; i >= 0; i--) {
int u = topo[i];
for (int s : succs[u]) hi[u] = min(hi[u], hi[s] - 1);
}
for (int i = 0; i < N; i++)
if (lo[i] > hi[i]) return false;
return true;
}
static bool completeEDF(const vector<char> &placed, int k, vector<int> *out) {
static vector<int> cnt;
static vector<vector<int>> bucket;
cnt.assign(N, 0);
bucket.assign(N + 2, {});
for (int v = 0; v < N; v++)
if (!placed[v])
for (int p : preds[v])
if (!placed[p]) cnt[v]++;
priority_queue<pair<int, int>, vector<pair<int, int>>, greater<pair<int, int>>> pq;
for (int v = 0; v < N; v++)
if (!placed[v] && cnt[v] == 0) {
if (lo[v] <= k + 1) pq.push({hi[v], v});
else
bucket[lo[v]].push_back(v);
}
for (int s = k; s < N; s++) {
for (int v : bucket[s + 1]) pq.push({hi[v], v});
if (pq.empty()) return false;
auto [h, v] = pq.top();
pq.pop();
if (h < s + 1) return false;
if (out) out->push_back(v);
for (int x : succs[v])
if (--cnt[x] == 0) {
if (lo[x] <= s + 2) pq.push({hi[x], x});
else
bucket[lo[x]].push_back(x);
}
}
return true;
}
// SplitMix64 seeding and xoshiro256** for the annealing hot path.
struct SearchRng {
using result_type=uint64_t;
uint64_t st[4];
explicit SearchRng(uint64_t x=1) { seed(x); }
void seed(uint64_t x) {
for(int i=0;i<4;i++) { x+=0x9e3779b97f4a7c15ULL; uint64_t z=x;
z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
z=(z^(z>>27))*0x94d049bb133111ebULL; st[i]=z^(z>>31); }
}
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
uint64_t operator()() {
uint64_t result=rotl(st[1]*5,7)*9, t=st[1]<<17;
st[2]^=st[0];st[3]^=st[1];st[1]^=st[2];st[0]^=st[3];st[2]^=t;st[3]=rotl(st[3],45);
return result;
}
};
static SearchRng rng(20260);
static inline double randomUnit() { return (rng() >> 11) * (1.0 / 9007199254740992.0); }
// Fast bounded sampling; multiplication avoids a hardware division.
static inline int randomInteger(int n) {
return (int)(((__uint128_t)rng() * (unsigned)n) >> 64);
}
static double Hest = 1;
static int filterSlack(const vector<char> &placed, int k, vector<int> &cnt) {
cnt.assign(N + 1, 0);
for (int v = 0; v < N; v++)
if (!placed[v]) {
if (hi[v] < k + 1) return -1;
cnt[hi[v]]++;
}
int cum = 0;
for (int d = k + 1; d <= N; d++) {
cum += cnt[d];
int sl = d - k - cum;
if (sl < 0) return -1;
if (sl == 0) return d;
}
return N;
}
static bool greedyOrder(int variant, double noise, vector<int> &ord, double deadline) {
ord.clear();
vector<int> scnt;
vector<char> placed(N, 0);
vector<int> cnt(N);
for (int v = 0; v < N; v++) cnt[v] = preds[v].size();
ll Orem = 0, Wrem = 0;
for (int v = 0; v < N; v++) {
Orem += O[v];
Wrem += W[v];
}
vector<double> nz(N);
for (int v = 0; v < N; v++) nz[v] = noise > 0 ? exp(noise * (randomUnit() * 2 - 1)) : 1.0;
int prev = -1;
vector<pair<double, int>> cand;
static vector<int> need, need_st;
static int stamp = 0;
need.assign(N, 0);
need_st.assign(N, 0);
stamp = 0;
for (int k = 0; k < N; k++) {
if (elapsed() > deadline) return false;
int dstar = filterSlack(placed, k, scnt);
if (dstar < 0) return false;
cand.clear();
int minHi = INT_MAX;
for (int v = 0; v < N; v++)
if (!placed[v] && cnt[v] == 0 && lo[v] <= k + 1 && hi[v] >= k + 1) {
minHi = min(minHi, hi[v]);
if (hi[v] > dstar) continue;
double key;
double ratio = (double)O[v] / (double)W[v] * nz[v];
if (variant == 0) key = ratio;
else if (variant == 2) {
key = ratio;
if (!succs[v].empty()) {
stamp++;
priority_queue<pair<double, int>, vector<pair<double, int>>, greater<pair<double, int>>> hq;
auto touch = [&](int u) {
for (int c : succs[u]) {
if (need_st[c] != stamp) {
need_st[c] = stamp;
need[c] = cnt[c];
}
if (--need[c] == 0) hq.push({(double)O[c] / (double)W[c], c});
}
};
touch(v);
double so = O[v], sw = W[v];
for (int st = 0; st < 24 && !hq.empty(); st++) {
int c = hq.top().second;
hq.pop();
so += O[c];
sw += W[c];
key = min(key, so / sw * nz[v]);
touch(c);
}
}
} else {
double marg = ((double)O[v] * (double)(Wrem - W[v]) - (double)W[v] * (double)(Orem - O[v])) / (double)B;
double sc = (prev >= 0 ? (double)successorValue(prev, v) / Hest - 0.002 * successorRisk(prev, v) / 1000.0 : 0.0);
key = 0.5 * marg * nz[v] - sc + (noise > 0 ? 1e-3 * noise * randomUnit() : 0);
}
cand.push_back({key, v});
}
sort(cand.begin(), cand.end());
bool ok = false;
for (auto &c : cand) {
int v = c.second;
placed[v] = 1;
if (hi[v] == minHi || completeEDF(placed, k + 1, nullptr)) { ok = true; }
if (ok) {
ord.push_back(v);
Orem -= O[v];
Wrem -= W[v];
for (int x : succs[v]) cnt[x]--;
prev = v;
break;
}
placed[v] = 0;
}
if (!ok) return false;
}
return true;
}
// Fixed-size position blocks accelerate precedence/window range checks.
static constexpr int RANGE_BLOCK = 32;
struct RangeSummary {
bitset<512> nodes;
ll sumO = 0, sumW = 0;
int lowSlack = INT_MAX, highSlack = INT_MAX;
};
struct AnnealState {
vector<int> ord, pos, lowAt, highAt;
vector<RangeSummary> blocks;
ll C = 0, G = 0, E = 0;
void rebuildBlock(int block) {
RangeSummary &z=blocks[block]; z=RangeSummary{};
int end=min(N,(block+1)*RANGE_BLOCK);
for(int k=block*RANGE_BLOCK;k<end;k++) {
int v=ord[k];z.nodes.set(v);z.sumO+=O[v];z.sumW+=W[v];
z.lowSlack=min(z.lowSlack,lowAt[k]);
z.highSlack=min(z.highSlack,highAt[k]);
}
}
void init(const vector<int> &o) {
ord=o;pos.assign(N,0);lowAt.resize(N);highAt.resize(N);
for(int k=0;k<N;k++){int v=ord[k];pos[v]=k;lowAt[k]=k+1-lo0[v];highAt[k]=hi0[v]-k-1;}
blocks.resize((N+RANGE_BLOCK-1)/RANGE_BLOCK);
for(int b=0;b<(int)blocks.size();b++)rebuildBlock(b);
Evaluation e=evaluateOrder(ord);C=e.cost;G=e.G;E=e.E;
}
};
// Query [l,r); direction -1 checks a left shift, +1 a right shift.
static inline bool rangeCheck(const AnnealState &s, int l, int r,
const bitset<512> &forbidden, int shift, int direction, ll &sumO, ll &sumW) {
sumO=0;sumW=0;
auto single=[&](int p)->bool {
int v=s.ord[p];if(forbidden[v])return false;
if(direction<0 && s.lowAt[p]<shift)return false;
if(direction>0 && s.highAt[p]<shift)return false;
sumO+=O[v];sumW+=W[v];return true;
};
while(l<r && l%RANGE_BLOCK)if(!single(l++))return false;
while(l+RANGE_BLOCK<=r) {
const auto &z=s.blocks[l/RANGE_BLOCK];
if((z.nodes & forbidden).any())return false;
if(direction<0 && z.lowSlack<shift)return false;
if(direction>0 && z.highSlack<shift)return false;
sumO+=z.sumO;sumW+=z.sumW;l+=RANGE_BLOCK;
}
while(l<r)if(!single(l++))return false;
return true;
}

enum { OP_ADJ, OP_INS, OP_BLK, OP_ARC, OP_SWP, OP_N };
static const char *OPNAME[OP_N] = {"adj", "ins", "blk", "arc", "swp"};
struct Move {
int type;
int a, len, t;
ll dC, dG, dE;
};
static bool evaluateBlock(const AnnealState &s, int a, int len, int t, Move &mv) {
mv.type = 0;
mv.a = a;
mv.len = len;
mv.t = t;
if (t == a || t < 0 || t + len > N || a < 0 || a + len > N || len < 1) return false;
const int *o = s.ord.data();
ll OA = 0, WA = 0;
for (int k = 0; k < len; k++) {
int x = o[a + k];
if (t + k + 1 < lo0[x] || t + k + 1 > hi0[x]) return false;
OA += O[x];
WA += W[x];
}
ll sO = 0, sW = 0;
if (t < a) {
if (len == 1) {
if (!rangeCheck(s,t,a,anc[o[a]],1,1,sO,sW)) return false;
} else {
bitset<512> u;
for (int k = 0; k < len; k++) u |= anc[o[a + k]];
if (!rangeCheck(s,t,a,u,len,1,sO,sW)) return false;
}
mv.dC = OA * sW - sO * WA;
} else {
if (len == 1) {
if (!rangeCheck(s,a+len,t+len,desc_[o[a]],1,-1,sO,sW)) return false;
} else {
bitset<512> u;
for (int k = 0; k < len; k++) u |= desc_[o[a + k]];
if (!rangeCheck(s,a+len,t+len,u,len,-1,sO,sW)) return false;
}
mv.dC = sO * WA - OA * sW;
}
int prv = a > 0 ? o[a - 1] : -1, nxt = a + len < N ? o[a + len] : -1;
int a0 = o[a], ae = o[a + len - 1], c, d;
if (t < a) {
c = t > 0 ? o[t - 1] : -1;
d = o[t];
} else {
c = o[t + len - 1];
d = t + len < N ? o[t + len] : -1;
}
mv.dG = (ll)-successorValue(prv, a0) - successorValue(ae, nxt) + successorValue(prv, nxt) - successorValue(c, d) + successorValue(c, a0) +
successorValue(ae, d);
mv.dE = (ll)-successorRisk(prv, a0) - successorRisk(ae, nxt) + successorRisk(prv, nxt) - successorRisk(c, d) + successorRisk(c, a0) +
successorRisk(ae, d);
return true;
}
static bool evaluateSwap(const AnnealState &s, int i, int j, Move &mv) {
mv.type = 1;
mv.a = i;
mv.t = j;
mv.len = 1;
if (i > j) swap(i, j), mv.a = i, mv.t = j;
if (j < i + 2 || i < 0 || j >= N) return false;
const int *o = s.ord.data();
int x = o[i], y = o[j];
if (desc_[x][y]) return false;
if (j + 1 < lo0[x] || j + 1 > hi0[x] || i + 1 < lo0[y] || i + 1 > hi0[y]) return false;
ll sO = 0, sW = 0;
bitset<512> forbidden=desc_[x] | anc[y];
if (!rangeCheck(s,i+1,j,forbidden,0,0,sO,sW)) return false;
mv.dC = sO * W[x] - O[x] * sW + O[y] * sW - sO * W[y] + O[y] * W[x] - O[x] * W[y];
int p = i > 0 ? o[i - 1] : -1, n1 = o[i + 1], p2 = o[j - 1], n2 = j + 1 < N ? o[j + 1] : -1;
mv.dG = (ll)-successorValue(p, x) - successorValue(x, n1) - successorValue(p2, y) - successorValue(y, n2) + successorValue(p, y) +
successorValue(y, n1) + successorValue(p2, x) + successorValue(x, n2);
mv.dE = (ll)-successorRisk(p, x) - successorRisk(x, n1) - successorRisk(p2, y) - successorRisk(y, n2) + successorRisk(p, y) +
successorRisk(y, n1) + successorRisk(p2, x) + successorRisk(x, n2);
return true;
}
static void applyRaw(vector<int> &ord, const Move &mv) {
if (mv.type == 1) {
swap(ord[mv.a], ord[mv.t]);
return;
}
int a = mv.a, len = mv.len, t = mv.t;
if (t < a) rotate(ord.begin() + t, ord.begin() + a, ord.begin() + a + len);
else
rotate(ord.begin() + a, ord.begin() + a + len, ord.begin() + t + len);
}
static void applyMove(AnnealState &s, const Move &mv) {
applyRaw(s.ord, mv);
int l, r;
if (mv.type == 1) {
l = mv.a;
r = mv.t;
s.pos[s.ord[l]] = l;
s.pos[s.ord[r]] = r;
s.lowAt[l]=l+1-lo0[s.ord[l]];s.highAt[l]=hi0[s.ord[l]]-l-1;
s.lowAt[r]=r+1-lo0[s.ord[r]];s.highAt[r]=hi0[s.ord[r]]-r-1;
} else {
l = min(mv.a, mv.t);
r = max(mv.a, mv.t) + mv.len - 1;
for (int k=l;k<=r;k++) { int v=s.ord[k];s.pos[v]=k;
s.lowAt[k]=k+1-lo0[v];s.highAt[k]=hi0[v]-k-1; }
}
s.C += mv.dC;
s.G += mv.dG;
s.E += mv.dE;
if(mv.type==1) {
s.rebuildBlock(l/RANGE_BLOCK);
if(l/RANGE_BLOCK!=r/RANGE_BLOCK)s.rebuildBlock(r/RANGE_BLOCK);
} else {
for(int block=l/RANGE_BLOCK;block<=r/RANGE_BLOCK;block++)s.rebuildBlock(block);
}
}
static vector<vector<int>> nbSucc;
static void buildNeighbors() {
nbSucc.assign(N, {});
const int K = 10;
for (int i = 0; i < N; i++) {
vector<pair<double, int>> v;
for (int j = 0; j < N; j++)
if (j != i) {
if (anc[i][j]) continue;
if ((desc_[i] & anc[j]).any()) continue;
if (lo[j] > hi[i] + 1 || lo[i] + 1 > hi[j]) continue;
double w = Sm[i * N + j] / Hest - 0.002 * Rm[i * N + j] / 1000.0;
v.push_back({-w, j});
}
int k = min((int)v.size(), K);
partial_sort(v.begin(), v.begin() + k, v.end());
for (int q = 0; q < k; q++) nbSucc[i].push_back(v[q].second);
}
}
static double opW[OP_N] = {0.05, 0.10, 0.10, 0.65, 0.10};
static int pickOperator() {
double r = randomUnit(), acc = 0;
for (int k = 0; k < OP_N; k++) {
acc += opW[k];
if (r < acc) return k;
}
return OP_N - 1;
}
static int pickDistance() {
if (randomUnit() < 0.6) return 1 + randomInteger(min(N, 10));
return 1 + randomInteger(N);
}
static bool propose(const AnnealState &s, int op, Move &mv) {
mv.type = -1;
if (N < 2) return false;
switch (op) {
case OP_ADJ: {
int a = randomInteger(N - 1);
return evaluateBlock(s, a, 1, a + 1, mv);
}
case OP_INS:
case OP_BLK: {
int len = op == OP_INS ? 1 : 2 + randomInteger(3);
if (len >= N) return false;
int a = randomInteger(N - len + 1), d = pickDistance();
int t = randomUnit() < 0.5 ? a - d : a + d;
if (t < 0 || t + len > N) t = (t < 0) ? a + d : a - d;
if (t < 0 || t + len > N) return false;
return evaluateBlock(s, a, len, t, mv);
}
case OP_ARC: {
int x = randomInteger(N);
if (nbSucc[x].empty()) return false;
int y = nbSucc[x][randomInteger(nbSucc[x].size())];
int px = s.pos[x], py = s.pos[y];
if (py == px + 1) return false;
int len = 1 + (randomUnit() < 0.4 ? randomInteger(3) : 0);
if (py > px) {
if (randomUnit() < 0.5) {
if (py + len > N) len = N - py;
return evaluateBlock(s, py, len, px + 1, mv);
} else {
if (px - len + 1 < 0) len = px + 1;
return evaluateBlock(s, px - len + 1, len, py - len, mv);
}
} else {
if (randomUnit() < 0.5) {
if (py + len > px) len = px - py;
return evaluateBlock(s, py, len, px - len + 1, mv);
} else {
if (px - len + 1 <= py) len = px - py;
return evaluateBlock(s, px - len + 1, len, py, mv);
}
}
}
case OP_SWP: {
if (N < 3) return false;
int i = randomInteger(N), d = 2 + (randomUnit() < 0.6 ? randomInteger(min(N, 12)) : randomInteger(N));
int j = i + d;
if (j >= N) { j = i - d; }
if (j < 0) return false;
return evaluateSwap(s, i, j, mv);
}
}
return false;
}
struct OperatorStats {
ll att[OP_N] = {}, leg[OP_N] = {}, acc[OP_N] = {}, imp[OP_N] = {};
};
static OperatorStats ST;
static vector<int> bestOrd;
static ScoreKey bestKey{-1, -1e300};
static bool haveBest = false;
static double tBest = -1, tFirstFeasible = -1;
static ll nPromote = 0;
static bool promote(const AnnealState &s) {
ScoreKey k = annealingScore(s.G, s.C, s.E);
if (haveBest && !betterScore(k, bestKey)) return false;
Evaluation e = evaluateOrder(s.ord);
if (!e.structOk || e.cost > B || e.cost != s.C || e.G != s.G || e.E != s.E) {
fprintf(stderr, "promote: verification mismatch (%s) -- rejected\n", e.why);
return false;
}
bestOrd = s.ord;
bestKey = k;
haveBest = true;
tBest = elapsed();
nPromote++;
if (tFirstFeasible < 0) tFirstFeasible = tBest;
return true;
}
static bool repairCost(AnnealState &s, double tEnd) {
AnnealState ref = s;
ll it = 0;
int stall = 0;
const int STALL = max(3000, 40 * N);
while (s.C > B) {
if ((++it & 255) == 0 && elapsed() > tEnd) break;
Move mv;
int op = pickOperator();
if (op == OP_ARC) op = OP_INS;
if (propose(s, op, mv) && mv.dC < 0) {
applyMove(s, mv);
stall = 0;
} else if (++stall > STALL) {
if (s.C <= ref.C) ref = s;
else
s = ref;
int k = 2 + randomInteger(5);
for (int q = 0; q < k; q++) {
Move m2;
if (propose(s, randomInteger(2) ? OP_INS : OP_BLK, m2)) applyMove(s, m2);
}
stall = 0;
}
}
if (s.C > B && ref.C < s.C) s = ref;
return s.C <= B;
}
static ll ITER = 0;
static bool moveFeasible(const AnnealState &s, const Move &mv) { return s.C + mv.dC <= B; }
static int descend(AnnealState &s, double tEnd, int stallLimit) {
int stall = 0;
int nimp = 0;
while (stall < stallLimit) {
if ((++ITER & 255) == 0 && elapsed() > tEnd) break;
int op = pickOperator();
Move mv;
ST.att[op]++;
if (!propose(s, op, mv) || !moveFeasible(s, mv)) {
stall++;
continue;
}
ST.leg[op]++;
double d = scoreDelta(s.G, mv.dG, mv.dC, mv.dE);
if (d > 0) {
applyMove(s, mv);
ST.acc[op]++;
ST.imp[op]++;
stall = 0;
nimp++;
} else
stall++;
}
return nimp;
}
static int pdKickMin = 2, pdKickMax = 6, pdStallMul = 30;
static void patternDescent(AnnealState cur, double tEnd) {
int stallLimit = max(2000, pdStallMul * N);
descend(cur, tEnd, stallLimit);
promote(cur);
AnnealState ref = cur;
while (elapsed() < tEnd) {
int k = pdKickMin + randomInteger(pdKickMax - pdKickMin + 1);
for (int q = 0; q < k; q++) {
int op = pickOperator();
Move mv;
for (int tries = 0; tries < 20; tries++) {
if (propose(cur, op, mv) && moveFeasible(cur, mv)) {
applyMove(cur, mv);
break;
}
}
}
descend(cur, tEnd, stallLimit);
ScoreKey kc = annealingScore(cur.G, cur.C, cur.E), kr = annealingScore(ref.G, ref.C, ref.E);
if (betterScore(kc, bestKey)) promote(cur);
if (!betterScore(kr, kc)) ref = cur;
else
cur = ref;
}
}
static double T0g = 0, T1g = 0;
static int saFallback = 0;
static ll nWorseSamples = 0;
static void anneal(AnnealState cur, double tEnd, double t1frac) {
vector<double> w;
for (int q = 0; q < 4000 && (int)w.size() < 400; q++) {
Move mv;
int op = pickOperator();
if (!propose(cur, op, mv) || !moveFeasible(cur, mv)) continue;
double d = scoreDelta(cur.G, mv.dG, mv.dC, mv.dE);
if (d < 0 && isfinite(d)) w.push_back(-d);
}
nWorseSamples = w.size();
if (w.size() < 30) {
saFallback = 1;
patternDescent(cur, tEnd);
return;
}
nth_element(w.begin(), w.begin() + w.size() / 2, w.end());
double m = w[w.size() / 2];
if (!(m > 0)) {
saFallback = 1;
patternDescent(cur, tEnd);
return;
}
T0g = m / log(2.0);
T1g = T0g * t1frac;
double t0 = elapsed(), T = T0g, progress = 0.0;
ScoreKey kcur = annealingScore(cur.G, cur.C, cur.E);
promote(cur);
while (true) {
if ((++ITER & 255) == 0) {
double now = elapsed();
if (now > tEnd) break;
double fr = (now - t0) / max(1e-9, tEnd - t0);
progress = max(0.0, min(1.0, fr));
T = T0g * pow(T1g / T0g, fr);
}
// Occasional compound perturbation: several individually valid moves
// are evaluated as a single transition, allowing intermediate setbacks.
if ((ITER & 2047) == 0 && N >= 4) {
AnnealState trial = cur;
int steps=2+randomInteger(3), completed=0;
for(int step=0;step<steps;step++) {
Move chosen; double best=-1e300; bool found=false;
for(int sample=0;sample<4;sample++) {
Move m;int typ=(randomUnit()<0.70 ? OP_ARC : OP_INS);
if(!propose(trial,typ,m))continue;
double value=scoreDelta(trial.G,m.dG,m.dC,m.dE);
if(!found||value>best){found=true;best=value;chosen=m;}
}
if(!found)break;
applyMove(trial,chosen);completed++;
}
if(completed && trial.C<=B) {
double d=scoreDelta(cur.G,trial.G-cur.G,trial.C-cur.C,trial.E-cur.E);
if(d>=0 || (isfinite(d) && randomUnit()<exp(d/T))) {
cur=std::move(trial);kcur=annealingScore(cur.G,cur.C,cur.E);
if(betterScore(kcur,bestKey))promote(cur);
}
}
}
int op = pickOperator();
Move mv;
ST.att[op]++;
if (!propose(cur, op, mv) || !moveFeasible(cur, mv)) continue;
ST.leg[op]++;
double d = scoreDelta(cur.G, mv.dG, mv.dC, mv.dE);
// Occasionally compare several directed-arc proposals before accepting.
// Other iterations retain the original single-proposal SA transition.
if (op == OP_ARC && randomUnit() < 0.75 - 0.25 * progress) {
for (int q=0;q<(progress<0.5 ? 5 : 3);q++) {
Move trial; ST.att[op]++;
if (!propose(cur,op,trial) || !moveFeasible(cur,trial)) continue;
ST.leg[op]++;
double td=scoreDelta(cur.G,trial.dG,trial.dC,trial.dE);
if (td>d) {mv=trial;d=td;}
}
}
bool acc = d >= 0 || (d > -INFINITY && randomUnit() < exp(d / T));
if (!acc) continue;
applyMove(cur, mv);
ST.acc[op]++;
if (d > 0) ST.imp[op]++;
if (d > 0) {
kcur = annealingScore(cur.G, cur.C, cur.E);
if (betterScore(kcur, bestKey)) promote(cur);
}
}
AnnealState b;
b.init(bestOrd);
descend(b, tEnd, max(2000, 30 * N));
promote(b);
}
// Population large-neighborhood search: rebuild a whole window with a
// randomized precedence/window-aware beam, then validate the exact result.
struct BeamState {
uint64_t mask=0; ll output=0; double value=0; int last=-1;
array<unsigned char,40> path{};
};
static bool beamRepair(const AnnealState &base, int st, int b,
                       int width, double noise, vector<int> &out,
                       double deadline) {
if(b<2||b>40||st<0||st+b>N)return false;
int node[40];uint64_t needMask[40]={};
for(int i=0;i<b;i++)node[i]=base.ord[st+i];
for(int i=0;i<b;i++)for(int j=0;j<b;j++)
if(anc[node[i]][node[j]])needMask[i]|=1ULL<<j;
const uint64_t full=(1ULL<<b)-1;
vector<BeamState> beam(1), next; beam[0].last=st?base.ord[st-1]:-1;
double H=max(1.0,(double)(Qsum+base.G));
for(int k=0;k<b;k++) {
if(elapsed()>=deadline)return false;
next.clear();int slot=st+k+1;
for(const auto &cur:beam) {
int count[41]={}; bool impossible=false;
for(int i=0;i<b;i++)if(!(cur.mask&(1ULL<<i))) {
int d=min(hi0[node[i]],st+b)-slot;
if(d<0){impossible=true;break;} count[d]++;
}
if(impossible)continue;
int cum=0,forced=st+b;
for(int d=0;d<b-k;d++) {
cum+=count[d];if(cum>d+1){impossible=true;break;}
if(cum==d+1){forced=slot+d;break;}
}
if(impossible)continue;
for(int i=0;i<b;i++)if(!(cur.mask&(1ULL<<i))) {
int v=node[i];if((needMask[i]&cur.mask)!=needMask[i])continue;
if(slot<lo0[v]||slot>hi0[v]||min(hi0[v],st+b)>forced)continue;
BeamState z=cur;z.mask|=1ULL<<i;z.path[k]=(unsigned char)i;
z.value+=(double)successorValue(cur.last,v)/H
           -0.002*(double)successorRisk(cur.last,v)/1000.0
           -(double)cur.output*(double)W[v]/(double)B;
// Fixed, seeded random perturbation diversifies otherwise identical beams.
z.value+=noise*(randomUnit()-0.5);
z.output+=O[v];z.last=v;
if(k==b-1&&st+b<N) {
int right=base.ord[st+b];z.value+=(double)successorValue(v,right)/H
    -0.002*(double)successorRisk(v,right)/1000.0;
}
next.push_back(z);
}
}
if(next.empty())return false;
sort(next.begin(),next.end(),[](const BeamState &x,const BeamState &y){return x.value>y.value;});
beam.clear();unordered_set<uint64_t> seen;seen.reserve(width*3+1);
for(const BeamState &x:next) {
uint64_t key=(x.mask<<6)|(uint64_t)(x.path[k]);
if(!seen.insert(key).second)continue;
beam.push_back(x);if((int)beam.size()>=width)break;
}
}
if(beam.empty())return false;
// The linearized beam ranking is only a heuristic. At completion, compare
// every surviving schedule using exact cost, exact score, and all constraints.
vector<int> trial=base.ord; bool found=false;
ScoreKey bestFinal{-1,-1e300};
for(const auto &x:beam) {
if(x.mask!=full)continue;
for(int i=0;i<b;i++)trial[st+i]=node[x.path[i]];
Evaluation e=evaluateOrder(trial);
if(!e.structOk||e.cost>B)continue;
ScoreKey key=annealingScore(e.G,e.cost,e.E);
if(!found||betterScore(key,bestFinal)){found=true;bestFinal=key;out=trial;}
}
return found;
}
static void populationSearch(double deadline) {
if(!haveBest||N<6)return;
vector<AnnealState> population;AnnealState seed;seed.init(bestOrd);population.push_back(seed);
int attempts=0;vector<int> proposal;
while(elapsed()<deadline) {
int pick=(attempts%4==0)?0:randomInteger((int)population.size());
AnnealState base=population[pick];
int limit=min(N,40);int b=min(limit,6+randomInteger(min(20,limit-5)));
int st=randomInteger(N-b+1),width=8+randomInteger(17);
double noise=(attempts%5==0?0.0:(0.00001+0.00040*randomUnit()));
attempts++;
if(!beamRepair(base,st,b,width,noise,proposal,deadline))continue;
Evaluation e=evaluateOrder(proposal);if(!e.structOk||e.cost>B)continue;
AnnealState candidate;candidate.init(proposal);promote(candidate);
bool duplicate=false;for(auto &p:population)if(p.ord==candidate.ord){duplicate=true;break;}
if(duplicate)continue;
if(population.size()<6)population.push_back(std::move(candidate));
else {
int worst=1;
for(int i=2;i<(int)population.size();i++)
if(betterScore(annealingScore(population[worst].G,population[worst].C,population[worst].E),
               annealingScore(population[i].G,population[i].C,population[i].E)))worst=i;
if(betterScore(annealingScore(candidate.G,candidate.C,candidate.E),
               annealingScore(population[worst].G,population[worst].C,population[worst].E)) || randomUnit()<0.08)
population[worst]=std::move(candidate);
}
if(haveBest && population[0].ord!=bestOrd)population[0].init(bestOrd);
}
}

static void exhaustivePolish(AnnealState &s, double deadline, int maxPasses) {
for (int pass = 0; pass < maxPasses && elapsed() < deadline; ++pass) {
AnnealState base = s;
Move selected{};
double selectedDelta = 0.0;
bool found = false;
auto test = [&](const Move &mv) {
if (base.C + mv.dC > B) return;
double d = scoreDelta(base.G, mv.dG, mv.dC, mv.dE);
if (!(d > selectedDelta + 1e-15)) return;
vector<int> next = base.ord;
applyRaw(next, mv);
Evaluation full = evaluateOrder(next);
if (!full.structOk || full.cost != base.C + mv.dC || full.G != base.G + mv.dG || full.E != base.E + mv.dE || full.cost > B) return;
if (betterScore(annealingScore(full.G, full.cost, full.E), annealingScore(base.G, base.C, base.E))) {
selected = mv;
selectedDelta = d;
found = true;
}
};
for (int a = 0; a < N && elapsed() < deadline; ++a) {
for (int len = 1; len <= 4 && a + len <= N && elapsed() < deadline; ++len) {
for (int t = 0; t + len <= N && elapsed() < deadline; ++t) {
if (t == a) continue;
Move mv;
if (evaluateBlock(base, a, len, t, mv)) test(mv);
}
}
}
for (int i = 0; i < N && elapsed() < deadline; ++i) {
for (int j = i + 2; j < N && elapsed() < deadline; ++j) {
Move mv;
if (evaluateSwap(base, i, j, mv)) test(mv);
}
}
if (!found) break;
applyMove(s, selected);
Evaluation check = evaluateOrder(s.ord);
if (!check.structOk || check.cost != s.C || check.G != s.G || check.E != s.E) {
s = base;
break;
}
}
}
struct AnnealingResult {
bool feasible = false;
vector<int> ord;
int repairRounds = 0;
double tStart2 = -1;
};
static AnnealingResult anneal(double TL, const vector<vector<int>> &extraSeeds) {
AnnealingResult res;
buf = inputBuffer;
bp = 0;
N = (int)readInt();
L0 = readInt();
B = readInt();
inverseBudget = 1.0 / (double)B;
Qk.resize(N);
O.resize(N);
W.resize(N);
Pout.resize(N);
Qsum = 0;
for (int i = 0; i < N; i++) {
Qk[i] = readMilli();
O[i] = readInt();
W[i] = readInt();
Pout[i] = readInt();
Qsum += Qk[i];
}
Sm.assign((size_t)N * N, 0);
Rm.assign((size_t)N * N, 0);
for (size_t i = 0; i < (size_t)N * N; i++) Sm[i] = (int)readMilli();
for (size_t i = 0; i < (size_t)N * N; i++) Rm[i] = (int)readMilli();
int M = (int)readInt();
edges.resize(M);
for (auto &e : edges) {
e.first = (int)readInt() - 1;
e.second = (int)readInt() - 1;
}
lo0.resize(N);
hi0.resize(N);
for (int i = 0; i < N; i++) {
lo0[i] = (int)readInt();
hi0[i] = (int)readInt();
}
vector<char>().swap(buf);
const char *ev;
string mode = DEFAULT_MODE;
if ((ev = getenv("ANNEAL_MODE"))) mode = ev;
ull seed = 20260;
if ((ev = getenv("MERGED_SEED"))) seed = strtoull(ev, nullptr, 10);
rng.seed(seed);
if (!buildPrecedence()) return res;
vector<int> edf;
vector<char> pl(N, 0);
bool hasEdf = completeEDF(pl, 0, &edf);
if (!hasEdf) edf.clear();
{
double sAvg = 0;
for (size_t i = 0; i < (size_t)N * N; i++) sAvg += Sm[i];
sAvg /= max(1, N * (N - 1));
Hest = max(1.0, (double)Qsum + sAvg * (N - 1));
}
buildNeighbors();
vector<vector<int>> seeds;
if (hasEdf) seeds.push_back(edf);
for (auto &o : extraSeeds) seeds.push_back(o);
vector<int> g;
if (elapsed() < TL && greedyOrder(0, 0, g, TL)) seeds.push_back(g);
if (elapsed() < TL && greedyOrder(1, 0, g, TL)) seeds.push_back(g);
if (elapsed() < TL && greedyOrder(2, 0, g, TL)) seeds.push_back(g);
AnnealState cheapest;
bool haveCheapest = false;
AnnealState startS;
bool haveStart = false;
ScoreKey startKey{-1, -1e300};
for (auto &o : seeds) {
Evaluation e = evaluateOrder(o);
if (!e.structOk) continue;
AnnealState s;
s.init(o);
if (!haveCheapest || s.C < cheapest.C) { cheapest = s; haveCheapest = true; }
if (s.C <= B) {
ScoreKey k = annealingScore(s.G, s.C, s.E);
if (!haveStart || betterScore(k, startKey)) {
startS = s;
startKey = k;
haveStart = true;
}
}
}
while (!haveStart && elapsed() < TL) {
if (!haveCheapest) {
vector<int> o;
++res.repairRounds;
if (greedyOrder(res.repairRounds % 3, 0.05 * (res.repairRounds % 6), o, TL)) {
cheapest.init(o); haveCheapest = true;
}
continue;
}
AnnealState s = cheapest;
if (res.repairRounds > 0) {
vector<int> o;
if (greedyOrder(res.repairRounds % 2 ? 2 : 0, 0.05 * (res.repairRounds % 6), o, TL)) s.init(o);
}
double slice = min(TL, elapsed() + max(0.3, 0.15 * TL));
res.repairRounds++;
if (repairCost(s, slice)) {
startS = s;
haveStart = true;
}
if (s.C < cheapest.C) cheapest = s;
}
if (!haveStart) {
if (haveCheapest) res.ord = cheapest.ord;
return res;
}
promote(startS);
res.tStart2 = elapsed();
if (mode == "pd") patternDescent(startS, TL);
else
anneal(startS, TL, DEFAULT_T1);
res.feasible = haveBest;
res.ord = bestOrd;
return res;
}
}
static const auto processStart = chrono::steady_clock::now();
static double elapsedSinceStart() { return chrono::duration<double>(chrono::steady_clock::now() - processStart).count(); }
int main(int argc, char **argv) {
{
const size_t CH = 1 << 20;
size_t got;
vector<char> tmp(CH);
while ((got = fread(tmp.data(), 1, CH, stdin)) > 0) inputBuffer.insert(inputBuffer.end(), tmp.begin(), tmp.begin() + got);
}
double timeLimit = 4.70;
if (argc > 1) timeLimit = atof(argv[1]) / 1000.0;
if (const char *e = getenv("SB_TIME")) timeLimit = atof(e);
if (const char *e = getenv("MERGED_TL")) timeLimit = atof(e);
timeLimit = max(0.01, min(timeLimit, 4.70));
bool logging = getenv("MERGED_LOG") != nullptr || getenv("SB_LOG") != nullptr;
bool noImprove = getenv("SB_NOIMPROVE") != nullptr;
int n = 0;
{
size_t i = 0;
while (i < inputBuffer.size() && isspace((unsigned char)inputBuffer[i])) ++i;
while (i < inputBuffer.size() && isdigit((unsigned char)inputBuffer[i])) n = n * 10 + (inputBuffer[i++] - '0');
}
if (n <= 0) {
printf("\n");
return 0;
}
if (n == 1) {
printf("1\n");
return 0;
}
fb::ConstructionResult f;
double budget = min(1.05, max(0.0, timeLimit * 0.23));
if (!getenv("MERGED_NOFB")) f = fb::construct(processStart, budget);
double constructionEnd = elapsedSinceStart();
auto accept = [&](const vector<int> &p, double &pts) -> bool {
if ((int)p.size() != n) return false;
if (fb::N == n) {
fb::Evaluation a = fb::evaluateOrder(p);
if (!a.structural || a.C > fb::Bud) return false;
pts = fb::scorePoints(a.G, a.C, a.E);
return true;
}
if (an::N != n) return false;
an::Evaluation e = an::evaluateOrder(p);
if (!e.structOk || e.cost > an::B) return false;
long double U = (long double)an::Qsum / 1000 + 100.0L * (n - 1);
long double q = U == 0 ? 1 : ((long double)(an::Qsum + e.G) / 1000) / U;
pts = (double)(100 * q * expl(-(long double)e.cost / an::B - 0.002L * e.E / 1000));
return true;
};
vector<int> bestOrder;
double bestPoints = -1;
if (f.hasBest) {
double p;
if (accept(f.best, p)) {
bestOrder = f.best;
bestPoints = p;
}
}
an::AnnealingResult a;
double annealingStart = elapsedSinceStart();
if (!f.exact && !(noImprove && bestPoints >= 0)) {
vector<vector<int>> seeds;
if (f.hasBest) seeds.push_back(f.best);
if (f.hasCheap) seeds.push_back(f.cheap);
double polishReserve = getenv("AN_DISABLE_POLISH") ? 0.0 : min(0.18, timeLimit * 0.08);
double lnsReserve = min(0.25, timeLimit * 0.07);
a = an::anneal(max(0.0, timeLimit - polishReserve - lnsReserve), seeds);
if(a.feasible && an::elapsed()<timeLimit-polishReserve) {
an::populationSearch(timeLimit-polishReserve);
if(an::haveBest) {a.ord=an::bestOrd; a.feasible=true;}
}
if (a.feasible) {
an::Evaluation e2 = an::evaluateOrder(a.ord);
double p;
if (e2.structOk && e2.cost <= an::B && accept(a.ord, p) && p > bestPoints) {
bestOrder = a.ord;
bestPoints = p;
}
}
}
if (!getenv("AN_DISABLE_POLISH") && !f.exact && an::N == n && a.tStart2 >= 0) {
vector<pair<double, vector<int>>> polishSeeds;
auto addPolishSeed = [&](const vector<int> &p) {
double pval;
if (!accept(p, pval)) return;
for (auto &old : polishSeeds)
if (old.second == p) return;
polishSeeds.push_back({pval, p});
};
addPolishSeed(bestOrder);
if (f.hasBest) addPolishSeed(f.best);
if (a.feasible) addPolishSeed(a.ord);
sort(polishSeeds.begin(), polishSeeds.end(), [](const auto &x, const auto &y) { return x.first > y.first; });
if (polishSeeds.size() > 2) polishSeeds.resize(2);
if (logging) fprintf(stderr, "PRE_POLISH points=%.12f seeds=%zu elapsed=%.6f\n", bestPoints, polishSeeds.size(), elapsedSinceStart());
double remaining = max(0.0, min(0.18, timeLimit - elapsedSinceStart()));
double polishEnd = an::elapsed() + remaining;
for (size_t i = 0; i < polishSeeds.size() && an::elapsed() < polishEnd; ++i) {
an::AnnealState polished;
polished.init(polishSeeds[i].second);
double sliceEnd = polishEnd;
if (polishSeeds.size() > 1) sliceEnd = min(polishEnd, an::elapsed() + remaining * (i == 0 ? 0.60 : 0.40));
an::exhaustivePolish(polished, sliceEnd, 32);
double extraPts = -1.0;
if (accept(polished.ord, extraPts) && extraPts > bestPoints) {
bestOrder = polished.ord;
bestPoints = extraPts;
}
}
if (logging) fprintf(stderr, "POST_POLISH points=%.12f elapsed=%.6f\n", bestPoints, elapsedSinceStart());
}
const vector<int> *out = nullptr;
bool feasible = bestPoints >= 0;
if (feasible) out = &bestOrder;
else if (f.hasCheap)
out = &f.cheap;
else if (!a.ord.empty())
out = &a.ord;
vector<int> ident;
if (!out) {
ident.resize(n);
iota(ident.begin(), ident.end(), 0);
out = &ident;
}
if (!feasible) fprintf(stderr, "MERGED: FEASIBILITY FAILURE, printing cheapest structural order (scores 0)\n");
string s;
s.reserve(n * 4);
for (int k = 0; k < n; ++k) {
s += to_string((*out)[k] + 1);
s += (k + 1 < n ? ' ' : '\n');
}
fwrite(s.data(), 1, s.size(), stdout);
fflush(stdout);
if (logging)
fprintf(stderr,
"MERGED n=%d exact=%d first_feasible_t=%.4f src=%s fb_end=%.3f an_start=%.3f sa_start=%.3f an_repair=%d feasible=%d "
"points=%.10f end=%.3f\n",
n, (int)f.exact, f.hasBest ? f.tFirst : (a.feasible ? an::tFirstFeasible : -1.0),
f.hasBest ? f.src.c_str() : (a.feasible ? "anneal" : "none"), constructionEnd, annealingStart, a.tStart2, a.repairRounds,
(int)feasible, bestPoints, elapsedSinceStart());
return 0;
}

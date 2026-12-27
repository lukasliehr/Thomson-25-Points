#include "verify.h"
static rig::Table T;
int main(int argc, char **argv) {
  using namespace rig;
  require(argc == 3);
  T.read(argv[1]);
  ifstream f(argv[2], ios::binary);
  require(bool(f));
  int n = 0, passed_count = 0;
  double start = clock();
  while (f.peek() != EOF) {
    int id;
    uint32_t size;
    require(bool(f.read((char *)&id, sizeof id)));
    require(bool(f.read((char *)&size, 4)) && size == 162);
    string word(size, '?');
    require(bool(f.read(word.data(), size)));
    Witness w;
    require(bool(f.read((char *)&w, sizeof w)));
    Graph g;
    require(g.parse(word));
    int64 b = bound(T, g, w);
    printf("%d %lld %d %.10f\n", id, (long long)b, int(passed(b)), double(b) / D - U);
    n++;
    passed_count += passed(b);
  }
  require(f.eof() && n > 0);
  fprintf(stderr, "checked %d, passed %d, CPU %.3f ms/graph\n", n, passed_count,
          (clock() - start) * 1e3 / CLOCKS_PER_SEC / n);
  return passed_count == n ? 0 : 1;
}

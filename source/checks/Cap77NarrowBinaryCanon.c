/* Project nauty 2.9.3 accelerates row permutations. The Python caller checks
   that the returned row permutation is a bijection and applies it itself. */
#include "nauty.h"
#include <stdint.h>

int binary_row_permutation(int h, int colours, const uint32_t *masks, uint32_t *perm) {
    const int n = h + colours;
    if (h < 1 || h > 9 || n > 60) return 0;
    int lab[64], partition[64], orbit[64];
    graph g[64], canonical[64];
    EMPTYGRAPH(g, 1, n);
    for (int i = 0; i < n; ++i) { lab[i] = i; partition[i] = 1; }
    partition[h - 1] = partition[n - 1] = 0;
    for (int j = 0; j < colours; ++j) {
        for (int i = 0; i < h; ++i) {
            if ((masks[j] >> i) & 1) ADDONEEDGE(g, i, h + j, 1);
        }
    }
    DEFAULTOPTIONS_GRAPH(options);
    options.getcanon = TRUE;
    options.defaultptn = FALSE;
    statsblk stats;
    densenauty(g, lab, partition, orbit, &options, &stats, 1, n, canonical);
    if (stats.errstatus != 0) return 0;
    for (int j = 0; j < h; ++j) perm[j] = lab[j];
    return 1;
}

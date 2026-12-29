/* Independent audit of the finite fixed-m step, ISO C99.
   cc -std=c99 -O2 experiments/degree_audit.c -o degree_audit
   Enumerate multiplicities, use Havel-Hakimi to test realizability,
   bound edges by both sets of row capacities, and bound triangles locally.
   Check the complete list of leading maximizers before tie-breaking. */
extern int printf(const char *, ...);

enum { MAX = 65, LOW = -6, HIGH = 6 };
static int m, freq[MAX], deg[MAX], total;
static int candidates[4][MAX], upper_scores[HIGH-LOW+1], winning[HIGH-LOW+1];
static const char label[] = "MSQR";
static int ntypes;
static int min(int a, int b) {return a < b ? a : b;}
static int pairs(int n) {return n*(n-1)/2;}
static int triples(int n) {return n*(n-1)*(n-2)/6;}

static int graphical(int n) {
    int a[MAX], i, j;
    for (i=0; i<n; ++i) a[i]=deg[i];
    for (i=0; i<n && a[i]>0; ++i) {
        if (a[i]>=n-i || a[i+a[i]]==0) return 0;
        for (j=i+1; j<=i+a[i]; ++j) --a[j];
        /* Reinsert the unaltered suffix into the sorted tail. */
        for (j=i+a[i]+1; j<n; ++j) {
            int t=a[j], k=j;
            if (t<=a[j-1]) break;
            while (k>i+1 && t>a[k-1]) {a[k]=a[k-1]; --k;}
            a[k]=t;
        }
    }
    return 1;
}

static void inspect(int n) {
    int i,j,a,b,w=0,s=0,twice=0,wedges_in_triangles=0,mask=0;
    int level[MAX];
    if (!graphical(n)) return;
    ++total;
    for (int t=0; t<ntypes; ++t) {
        for (i=1; i<=m && freq[i]==candidates[t][i]; ++i) {}
        if (i>m) mask=1<<t;
    }
    if (!mask) mask=16; /* Other degree sequence. */
    for (i=0; i<n; ++i) {
        w+=pairs(deg[i]);
        s+=triples(deg[i]);
        int common=0;
        /* At most d_i neighbors. Each contributes at most d_j-1
           or d_i-1 common neighbors. Each local triangle counts twice. */
        for (j=0; j<=deg[i]; ++j)
            if (i!=j) common+=min(deg[i],deg[j])-1;
        wedges_in_triangles+=min(common/2,m-deg[i]);
    }
    int k=n, three=0;
    for (a=1; a<deg[0]; ++a) {
        while (deg[k-1]<=a) --k;
        level[a]=k;
        for (b=1; b<=a; ++b) {
            int u=k, v=level[b], x=0, y=0;
            for (i=0; i<u; ++i) x+=min(deg[i],v-1);
            for (j=0; j<v; ++j) y+=min(deg[j],u-(j<u));
            int edge=min(x,y);
            if (a==b) {edge=2*(edge/2); three+=edge/2;}
            twice+=edge*(a==b?1:2);
        }
    }
    int f=s+twice/2+6*(min(three,wedges_in_triangles)/3);
    for (int d=LOW; d<=HIGH; ++d) {
        int j=d-LOW, val=f+2*d*w;
        if (val>upper_scores[j]) {winning[j]=0;upper_scores[j]=val;}
        if (val==upper_scores[j]) winning[j]|=mask;
    }
}

static void enumerate(int rem, int v, int n) {
    if (v==0) {
        if (!rem && n>deg[0]) inspect(n);
        return;
    }
    for (int c=0; c*v<=rem; ++c) {
        freq[v]=c;
        if (c) deg[n+c-1]=v;
        if (n+c==0 || n+c+rem-c*v>deg[0]) enumerate(rem-c*v,v-1,n+c);
    }
    freq[v]=0;
}

static void types(void) {
    for (int t=0;t<4;++t) for (int i=0;i<MAX;++i) candidates[t][i]=0;
    candidates[0][1]=2*m;
    candidates[1][1]=m;
    candidates[1][m]=1;
    int h=2;
    while (pairs(h+1)<=m) ++h;
    int b=m-pairs(h);
    candidates[2][h]=b;
    candidates[2][h-1]=h-b;
    ++candidates[2][b];
    ntypes=3;
    if (b==1) {candidates[3][h-1]=h; candidates[3][1]=2; ++ntypes;}
}

int main(void) {
    int records=0,ties=0;
    for (m=3;m<=32;++m) {
        types();
        for (int j=0;j<=HIGH-LOW;++j) {upper_scores[j]=-100000;winning[j]=0;}
        total=0;
        enumerate(2*m,m,0);
        records+=total;
        printf("%2d %7d",m,total);
        for (int j=0;j<=HIGH-LOW;++j) {
            int b=winning[j];
            if (!b || (b&16)) return 1;
            if (b&(b-1)) ++ties;
            printf(" ");
            for (int t=0;t<ntypes;++t) if (b&(1<<t)) printf("%c",label[t]);
            if (m==32 && j==-5-LOW && (upper_scores[j]!=0 || b!=3)) return 2;
        }
        printf("\n");
    }
    printf("Degree sequences: %d. Leading ties: %d.\n",records,ties);
    return records!=2452741 || ties!=6;
}

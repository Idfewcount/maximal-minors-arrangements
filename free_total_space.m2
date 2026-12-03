-- free_total_space.m2
-- Proposed standalone implementation of the five parts described in the
-- revised manuscript "Geometry of some determinantal arrangements".
-- Run: M2 --script free_total_space.m2
-- All calculations are over QQ. Test with Macaulay2 1.22 before publication.

say = s -> (stdio << s << endl << flush);

-- Graded logarithmic derivations, with coefficient-degree convention.
ld = L -> (
    A := ring first L;
    N := numgens A;
    k := #L;
    J := matrix apply(L, f -> apply(gens A, v -> diff(v,f)));
    H := diagonalMatrix apply(L, f -> -f);
    src := A^(toList(N:0) | toList(k:-1));
    tgt := A^(apply(L, f -> (first degree f) - 1));
    phi := map(tgt,src,J | H);
    assert isHomogeneous phi;
    proj := map(A^N,src,id_(A^N) | map(A^N,A^k,0));
    image(proj * gens ker phi)
);
coeffDegrees = D -> sort flatten degrees source mingens D;
logCheck = (L,F) -> (
    A := ring first L;
    all(F, v -> all(L, f -> (
        df := sum(numgens A, j -> v#j * diff(A_j,f));
        isSubset(ideal df,ideal f)
    )))
);

say "=== Part 1. Free subarrangement D0 ===";
R0 = QQ[X_(1,1)..X_(3,5)];
M0 = transpose genericMatrix(R0,X_(1,1),5,3);
-- Internally all column and graph indices are zero-based.
I0 = {{0,1,3},{0,2,4},{0,3,4},{1,2,4},{1,3,4},{2,3,4}};
L0 = apply(I0,I -> det M0_I);
f0 = product L0;
rowField = (r,s) -> flatten apply(3,i -> apply(5,j -> if i==r then M0_(s,j) else 0_R0));
colField = (i,k,h) -> flatten apply(3,r -> apply(5,j -> if j==i then h*M0_(r,k) else 0_R0));
F0 = flatten(for r from 0 to 2 list for s from 0 to 2 list rowField(r,s));
F0 = F0 | apply(4,k -> colField(k,k,1_R0));
F0 = F0 | {colField(2,4,1_R0),colField(0,3,det M0_{0,2,4})};
assert(#F0 == 15);
assert(logCheck(L0,F0));
-- Since the fields are logarithmic and the degree sum is 18, their
-- determinant is a scalar times f0. Determine the scalar at one point.
p0 = matrix(QQ,{{1,0,0,2,7},{0,1,0,3,-1},{0,0,1,5,4}});
ev0 = matrix{flatten entries p0};
f0p = sub(f0,ev0);
assert(f0p != 0);
ratio0 = det sub(matrix F0,ev0) / f0p;
assert(ratio0 == -1);
say("Saito determinant constant: " | toString ratio0);
D0mod = ld L0;
assert(coeffDegrees D0mod == (toList(14:1) | {4}));
say("D0 generator degrees: " | toString coeffDegrees D0mod);
say betti res prune D0mod;

say "=== Part 2. Chart and normal form ===";
C0 = QQ[a_3..a_5,b_3..b_5,c_3..c_5];
Z0 = matrix{{a_3,a_4,a_5},{b_3,b_4,b_5},{c_3,c_4,c_5}};
N0 = matrix{{1,0,a_3,a_4,a_5},{0,1,b_3,b_4,b_5},{0,0,c_3,c_4,c_5}};
fchart = product apply(I0,I -> det N0_I);
assert(fchart == c_4*(b_3*c_5-b_5*c_3)*(b_4*c_5-b_5*c_4)*(a_5*c_3-a_3*c_5)*(a_5*c_4-a_4*c_5)*det Z0);
say "Part 2a: chart polynomial verified.";
-- Clear the denominators of c=h(X)u. All six chart factors are linear
-- in c, so substituting delta*c multiplies the product by delta^6.
B0 = QQ[A_3..A_5,B_3..B_5,u,v,w];
delta0 = A_4*B_5-A_5*B_4;
epsilon0 = A_3*B_5-A_5*B_3;
C3num = A_3*B_5*u-A_5*B_3*v-epsilon0*w;
C4num = A_4*B_5*u-A_5*B_4*v;
C5num = A_5*B_5*(u-v);
change0 = map(B0,C0,{A_3,A_4,A_5,B_3,B_4,B_5,C3num,C4num,C5num});
-- delta^6 * kappa * Q_s, with s=A4*B5/(A5*B4).
rhs0 = delta0^3*A_5^2*B_5^2*epsilon0^3*u*v*w*(u-w)*(v-w)*(A_5*B_4*v-A_4*B_5*u);
assert(change0(fchart) == rhs0);
say "Part 2b: cleared normal-form identity verified.";
hnum = matrix{{B_5*A_3,-A_5*B_3,-epsilon0},{B_5*A_4,-A_5*B_4,0},{B_5*A_5,-A_5*B_5,0}};
assert(det hnum == A_5*B_5*epsilon0*delta0);
say "Part 2c: determinant of h verified.";
-- Compare entries, not graded Matrix objects: the two column matrices
-- may have different source and target degrees in Macaulay2 1.22.
-- The following three polynomial equalities are exactly
-- hnum * (1,1,1)^T = (0,delta0,0)^T.
assert(hnum_(0,0) + hnum_(0,1) + hnum_(0,2) == 0_B0);
assert(hnum_(1,0) + hnum_(1,1) + hnum_(1,2) == delta0);
assert(hnum_(2,0) + hnum_(2,1) + hnum_(2,2) == 0_B0);
say "Part 2d: h(1,1,1)^T = e_4 verified entrywise.";
say "Chart equation, determinant of h and cleared normal-form identity verified.";

say "=== Part 3. Saito criterion for the total space ===";
Qring = QQ[s,x,y,z];
QL = {x,y,z,x-z,y-z,y-s*x};
Qpol = product QL;
Qfields = {{0_Qring,x,y,z},{s*x-y,0_Qring,0_Qring,0_Qring},{s*(y-z),0_Qring,y*(y-z),0_Qring},{y-s*z,0_Qring,y*(x-z),z*(x-z)}};
assert(logCheck(QL,Qfields));
assert(det matrix Qfields == Qpol);
say "The four fields are logarithmic; their Saito determinant is Q.";

say "=== Part 4. Reduced rational fibres ===";
Fr = QQ[xx,yy,zz];
for s0 in {-2_QQ,-1_QQ,1_QQ,2_QQ,3_QQ,1/2} do (
    F := {xx,yy,zz,xx-zz,yy-zz,yy-s0*xx};
    D := ld F;
    d := coeffDegrees D;
    say("s = " | toString s0 | ": generator degrees " | toString d);
    if s0 == 1 then assert(d == {1,2,3}) else assert(#d > 3);
);
say "s=0 is omitted from the reduced-fibre computation: y occurs twice.";

say "=== Part 5. All non-empty graph classes on five vertices ===";
-- Generate all 5! permutations without an external package.
permsOf = L -> if #L == 0 then {{}} else flatten apply(L, a -> apply(permsOf select(L,b -> b != a), q -> {a} | q));
V5 = toList(0..4);
E5 = subsets(5,2);
P5 = permsOf V5;
assert(#P5 == 120);
canonical = G -> first sort apply(P5,p -> sort apply(G,e -> sort {p#(e#0),p#(e#1)}));
-- The 1023 non-empty labelled graphs are grouped by their canonical edge list.
allGraphs = flatten(for k from 1 to 10 list subsets(E5,k));
assert(#allGraphs == 1023);
classes = sort unique apply(allGraphs,canonical);
assert(#classes == 33);
-- For at most five vertices a non-chordal graph has an induced 4- or 5-cycle.
chordal5 = G -> not any(subsets(5,4) | subsets(5,5), W -> (
    induced := select(G,e -> all(e,i -> member(i,W)));
    all(W,i -> #select(induced,e -> member(i,e)) == 2)
));
complementEdge = e -> select(V5,i -> not member(i,e));
labelGraph = G -> apply(G,e -> apply(e,i -> i+1));
-- Characteristic polynomial of the Gale transversal arrangement in C^3.
-- Coefficients are listed in descending degree order; star graphs are rank 2.
chiCoeffs = G -> (
    e := #G;
    if e == 1 then {1,-1,0,0} else if any(V5,i -> all(G,g -> member(i,g))) then {1,-e,e-1,0} else (
        ng := #select(V5,i -> any(G,g -> member(i,g)));
        dg := #select(subsets(G,2), p -> not any(p#0,i -> member(i,p#1)));
        {1,-e,2*e-ng+dg,-(e+dg-ng+1)}
    )
);
Rg2 = QQ[Y_(1,1)..Y_(2,5)];
Mg2 = transpose genericMatrix(Rg2,Y_(1,1),5,2);
Rg3 = QQ[T_(1,1)..T_(3,5)];
Mg3 = transpose genericMatrix(Rg3,T_(1,1),5,3);
Rt = QQ[q_1..q_3];
Pts = {{1,0,0},{0,1,0},{0,0,1},{2,3,5},{7,-1,4}};
free2count = 0;
free3count = 0;
free3NonfreeTrans = 0;
Gbow = {{0,1},{0,2},{0,3},{0,4},{1,2},{3,4}};
GK4 = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
Gzero = canonical {{2,4},{1,3},{1,2},{0,3},{0,2},{0,1}};
for G in classes do (
    L2 := apply(G,e -> det Mg2_e);
    L3 := apply(G,e -> det Mg3_(complementEdge e));
    Lt := apply(G,e -> det matrix{Pts#(e#0),Pts#(e#1),{q_1,q_2,q_3}});
    D2 := ld L2;
    D3 := ld L3;
    Dt := ld Lt;
    d2 := coeffDegrees D2;
    d3 := coeffDegrees D3;
    dt := coeffDegrees Dt;
    free2 := #d2 == 10;
    free3 := #d3 == 15;
    freeT := #dt == 3;
    if free2 then (free2count = free2count + 1; assert(chordal5 G););
    if free3 then (free3count = free3count + 1; if not freeT then free3NonfreeTrans = free3NonfreeTrans + 1;);
    say("G=" | toString labelGraph G | "; omitted minors=" | toString apply(select(E5,e -> not member(e,G)),e -> apply(complementEdge e,i -> i+1)) | "; D2 degrees=" | toString d2 | "; D3 degrees=" | toString d3 | "; transversal degrees=" | toString dt | "; chi coefficients=" | toString chiCoeffs G);
    if G == Gzero then (assert free3; assert(not freeT); assert(chiCoeffs G == {1,-6,12,-7}););
    if G == GK4 then (assert(not free3); assert freeT; assert(chiCoeffs G == {1,-6,11,-6}););
    if G == Gbow then (
        assert(not free3); assert(not freeT);
        assert(d3 == (toList(13:1) | toList(5:4)));
        assert(chiCoeffs G == {1,-6,12,-7});
        say "Bowtie minimal resolution:"; say betti res prune D3;
    );
);
say("Free D2 classes: " | toString free2count);
say("Free D3 classes: " | toString free3count);
say("Free D3 classes with non-free transversal: " | toString free3NonfreeTrans);
assert(free2count == 15);
assert(free3count == 10);
assert(free3NonfreeTrans == 4);
say "done";

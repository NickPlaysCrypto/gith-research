# Uniform repair by null-homotopic walks on the four-switch family

13 December 2026 · Research draft · Written proof and conditional Lean theorems

## Result and limits

There is an obstruction to the precise proposal from the preceding adversarial report. No fixed substitution of edge paths that always gives a flat finite assignment can have all its comparison walks null-homotopic on the hard joined instances. This holds even without a bound on path length.

The construction separates **the tests** from **the repair map**. The explicit repair on the enlarged complex is 13-Lipschitz and costs at most 14 times the optimum. Both constants are sharp for this rule.

1. Choose the fixed input group in the one-word reduction as in §2. Use an effectively specified hard subfamily of words. The original geometric compiler is unchanged. Besides the triangles, use a linear number of common null-homotopic walks, each of length 4, 8 or 12. Their maximum normalized Hamming error bounds the worst edge cost of a same-degree repair by a constant independent of the word and the degree.
2. Add an identical set of vertices to both point clouds. Their plateau complexes acquire disks along those walks. Now the original triangle test on the **enlarged** clouds alone admits such a uniform linear repair. The old clouds embed isometrically in the new ones before the optional logarithmic approximation. Each disk adds an $S^2$ summand up to homotopy. No fundamental group changes.
3. The switch still moves exactly two points and exchanges exactly four unordered distances between 56 and 58. Every labelled distance profile agrees across the switch. Both persistent group and homotopy interleaving distances retain the undecidable 0 versus 1 gap of the four-switch reduction. Even deciding whether a specified four-edge loop contracts in the joined plateau is undecidable on this family.

The existence claims use a fixed finitely presented torsion-free group with undecidable word problem and a finite obstruction extracted from a torsion-free non-sofic group. See §2. We use maximum errors over triangles and over edges, with normalized Hamming distance. We make no distributional, bounded-valence, or uniform mean-error claim. The bare triangles of the original plateau still fail by the earlier drift example.

The new points, extra probes and decorated inputs matter. This is not a result for arbitrary existing presentations or for an unmodified old decoder with contractible substitution paths. The argument is mathematical work for review. The replay guide identifies the precise inputs to the checked quantitative theorem and the remaining written steps.

## 1. Why the old substitution cannot work

Let $K$ be connected, $F=\pi_1(K^{(1)})$ and $p:F\to\pi_1(K)$ the quotient by face boundaries. A fixed assignment of replacement paths $P_e$ with the endpoints of each edge, reversed on inverse edges, is a vertex-fixing graph map. It induces an endomorphism $f$ of $F$.

Suppose reading these paths on **every** finite permutation edge labelling always produces a flat labelling. Every finite permutation representation of $F$ is realized by edge labels, by making the labels of a spanning tree trivial. Thus $f$ sends each based face boundary to an element invisible to every finite symmetric group. A free group is residually finite, so each such element is the identity. The map factors as $f=s p$ for $s:\pi_1(K)\to F$. If each $P_e e^{-1}$ contracts in $K$, then $pf=p$. Surjectivity gives $ps=1_{\pi_1(K)}$. Hence $\pi_1(K)$ embeds in a free group. This is impossible when it has a nonidentity element invisible in all finite images. See the checked **finiteLaw** and **noSection** lemmas.

Conversely a section suffices. Choose tree paths $t_v$ from the basepoint. Replace an edge $uv$ by $t_u^{-1}$ followed by a loop representing $s(p([t_u(uv)t_v^{-1}]))$ and then $t_v$. Choose inverse paths in the opposite orientation. The projected replacements agree with the old edges, and the products around faces cancel in $F$. If the quotient is free, lift its basis to obtain a section. This argument also applies to the enlarged complexes.

For the old decoder one can see the failure directly. In the notation of §3, the C-spoke at the target $P_R$ of a marked occurrence is reconstructed using $b_i$ instead of $d_i$. Its discrepancy reads $d_i b_i^{-1}$ up to orientation and base point. This is the marked generator $y$ for a positive occurrence of $y$. It survives on the hard joined branch even though all finite models kill it. The replacement path is not a legal null-homotopic test in that branch.

## 2. A fixed presentation with visible prefix identities

### External inputs

* Let $H=\langle h_1,\ldots,h_r\mid R\rangle$ be a torsion-free finitely presented group with undecidable word problem. See the Boone construction discussed in [Bridson, proof of Theorem 3.2, p. 11](https://arxiv.org/pdf/0810.0390#page=11).
* Fix a presentation $S$ on finitely many named generators of infinite order, with the following obstruction for some $0<\delta<1$. If all relators have permutation error less than $\delta$, at least one named generator fixes a fraction at least $\delta$. Obtain it from [Sandhu and Thom, Theorem A](https://arxiv.org/pdf/2610.24836#page=1) by taking a finite set witnessing non-soficity, including the identity, naming each nonidentity member, and imposing all partial multiplication equations internal to the set. Inverses and occurrences of 1 are read in the usual way. The map into the source group witnesses infinite order. Shrinking the tolerance if necessary gives the stated obstruction. The presentation itself is non-sofic, since a sofic approximation on the named elements and the finitely many relevant products would contradict the obstruction. For this family we can specify the tolerance without enumerating the seed. The following derivation uses the finite inequality of [Sandhu and Thom, Theorem 3.1, (11)](https://arxiv.org/pdf/2610.24836#page=5), the incidence counts in their §§2 and 5, and the geometric model of Proposition 4.2 and Lemma 4.3. We treat these preprint results as external hypotheses.

### A numerical tolerance for the seed

Put $q_0=9\cdot10^{22}+1$, $r_0=10^6$, $s_0=(q_0-1)/10$. Use the edge elements in that paper, allowing identity edge elements. For each ordered distinguished rectangle with word $xy^{-1}zw^{-1}$ include the three elements $a=xy^{-1}$, $b=az$, $c=bw^{-1}$. Take the union of these elements, the edge elements and the identity as a set in their group. The seed uses the internal products of this set. Its named elements have infinite order by torsion-freeness, and every rectangular element $c$ is nonidentity.

Take $\delta=10^{-36}$. Suppose every product defect and every named fixed fraction are below $\delta$. Extend the assigned permutations by sending 1 to 1. Each triangle $xy=z$ costs below $\delta$. For rectangles use the oriented products $ay=x$, $az=b$, $cw=b$. They cost less than $3\delta$ in total, so each evaluated rectangle fixes less than $4\delta$ of the points. This orientation avoids any extra estimate for an inverse. The cited inequality now forces

$$
q_0^5/5 \le r_0^2((q_0-1)q_0^5-s_0^5)\delta+(r_0^2/8)s_0^5(4\delta)
\le r_0^2 q_0^6\delta .
$$

But $r_0^2q_0\delta<1/5$. This proves the obstruction conditional on the cited inputs. The Lean lemma **fragmentSeed** carries out the transfer. The bound gives a specified tolerance for a mathematically defined finite set. Computing a presentation table or an economical instance is a separate matter. An alternative seed using a distinct name for each rectangle and no tree relations is described in the topology review, §6. Its defining list avoids a group equality oracle.

### Mitosis with a direct faithfulness proof

Use the classical mitosis relations of Baumslag, Dyer and Heller, as in [Löh, Definition 4.1](https://loeh.app.uni-regensburg.de/preprints/bcd.pdf#page=11). Our conjugator convention corresponds to $d=D^{-1}$ and $s=E^{-1}$ in that definition. Adjoin two letters $D,E$ to $H$ and impose for all generators $x,y$ of $H$

$$
D^{-1}xD=x(E^{-1}xE),\qquad [E^{-1}xE,y]=1.
$$

Call the finite presentation $M$. The identities hold for every element of the first copy of $H$. Its conjugate by $E$ commutes with it, so the map $g\mapsto g(E^{-1}gE)$ is multiplicative. Agreement with conjugation by $D$ on generators suffices.

There is no collapse of $H$. On $H\times H$ act by $L_g(u,v)=(gu,v)$, $D(u,v)=(u,u^{-1}v)$ and $E(u,v)=(v,u)$. Then $D^{-1}L_gD$ translates both coordinates on the left by $g$, and $E^{-1}L_gE$ translates the second. Since $L$ is faithful, $H$ embeds in $M$. No claim about torsion elsewhere in $M$ is needed. The shear, faithfulness, commutation, product, inverse and list steps are checked in Lean.

### Coding a word

For an input $w=x_1\cdots x_n$ in the original signed alphabet of $H$, put $J=E E^{-1}D D^{-1}$ and
$\widetilde w=J x_1 J x_2\cdots x_n J$. This is the same element as $w$. Use the original protective substitution $\sigma(h)=X_h s^{-1}$ on all names of $M$, extended to signed words. Use disjoint generator sets for $S$ and the substitution. Take a marker $y$ and impose the fixed substituted relators of $M$, the seed relators, and the single varying relation

$$
q=y\,\sigma(\widetilde w)=1 .
$$

This is exactly the previous syntax $y\sigma(u)^{-1}$ with $u=\widetilde w^{-1}$. Its literal length is $10n+9$. Do **not** reduce before compilation. The alphabet and number of relators are fixed. The padding is a change in the encoding of the hard inputs, not a new word-problem oracle. Only the positions of the prefixes will matter.

On trivial input $y=1$. On nontrivial input assign $y\mapsto(w^{-1},0)$, $s\mapsto(1,1)$ and $X_h\mapsto(h,1)$ in $M\times\mathbb Z$. The first coordinate of $y$ has infinite order by torsion-freeness of $H$ and faithfulness. All other substituted input names have infinite order by the second coordinate. The seed embeds by free product, and its named elements also have infinite order. This is the infinite-order condition needed at the next stage, even if the input word visits the identity arbitrarily often.

## 3. The actual graph and its path identities

We spell out the previously used compiler conventions to make contractibility checkable in the full group, without taking finite quotients. Use the fundamental **groupoid** on the colors, with paths composed in traversal order. In an edge assignment multiply in the same written order.

The named input includes $a=y$ and other letters $x$. The compiler adds $b,c,d$, the four Higman relators $uv u^{-1}v^{-2}$ cyclically around $(a,b,c,d)$, conjugacies $t_x^{-1}x t_x=a$, and a final letter $z$. Split imposes $z^{-1}a=1$ and $zb^{-1}=1$. Joined imposes $z^{-1}azb^{-1}=1$. The compiler uses an equivalent prepared list with the following operations.

* Keep the four Higman words and each conjugacy word followed by the inverse of the last Higman word as a basis. Include inverse copies. Every basis word dies in the full presentation.
* Balance each input relator by appending copies of basis words or their inverses. Each such piece has length at most nine. Append missing-letter inverse pairs. The split switch words include fixed Higman corrections. The joined cycle is their concatenation after padding.
* Each signed occurrence is a row. The occurrences of a letter form an alternating-sign chain. A private two-letter cycle joins each consecutive pair. The last and first occurrences of each chain form successive pairs in one common cycle. Each prepared word is a cycle. Each row has three slots, one in the word and two in the links.

At the plateau $56\le u<58$ there are three color vertices $A,B,C$ and ordinary bipartite vertices. A color spoke $Xv$ exists exactly when demanded by the mask of $v$. A triangle consists of one ordinary edge and a common color. Thus for a vertex demanding $X,Y$ the two-edge path

$$T_{XY}(v)=(X,v,Y)$$

has the same groupoid value along an ordinary component demanding both colors. A single step uses two triangles. At a triple vertex $T_{AB}T_{BC}=T_{AC}$ by backtracking.

For each row $i$, the sources are $P_L,Y_R,Z_L$ and the targets are $P_R,Y_L,Z_R$ in that order. The paths $T_{BC}$ at the three sources coincide with $b_i=T_{BC}(P_L)$ and at the targets with $d_i=T_{BC}(P_R)$. Each source and corresponding target share an AC component. The outgoing AB path $a_j$ at a source agrees with the incoming AB path at the next target of its variable cycle. These facts follow from the two direct edges, the BC arms and the three-edge AC and AB paths in the compiler. Each pair component is a path of at most five ordinary edges.

At a slot $j$ of row $i$ this gives
$$a_j b_i=a_{j-1}d_i,\qquad q_i=d_i b_i^{-1},\qquad a_j=a_{j-1}q_i.$$
The index $j-1$ is cyclic. Going around a cycle gives the ordered product relation. Each private link says $q_i q_{i'}=1$. Thus all $q_i$ are the signed values of their letter at the first positive occurrence. Denote that four-edge representative by $R_x$. The wrap cycle freely cancels. Every prepared word holds, so undoing the padding and basis corrections recovers every original relation. In particular the mitosis laws hold in the actual fundamental group. These equalities are finite derivations using triangles, cancellation and the presentation. They already prove the nullity assertions below. No test searches for a null-homotopy.

Conversely, given any group satisfying the letter relations, assign $q_i$ their signed values, choose one freely specified $b_i$ per row and one initial $a_0$ per cycle, and use the recurrence. Put $d_i=q_i b_i$, and on each AC component set $T_{AC}=a_j b_i$. At each ordinary vertex choose one root spoke and recover the rest from the transitions. On each ordinary edge use the inverse left spoke followed by the right spoke of a common color. The result is independent of that color and all triangles are flat. This converse also witnesses directly that a surviving letter gives a noncontractible graph loop.

## 4. The new verifier

Always test the original triangles. In addition, test only the following **common** walks on both sides. They use color spokes exclusively. Each quoted length counts actual graph edges. The algorithm is system.py.

| Walk | Length | Reason it contracts |
|---|---:|---|
| $q_i(R_x^{\pm1})^{-1}$ for every occurrence other than its first positive representative | 8 | Private two-letter chains |
| $a_0^{-1}a_j$ at the start of each suffix piece of the varying word, after the literal $q$ | 4 | The full $q$ and preceding pieces are relators or inverse pairs |
| $D_j^{-1}P_j E_j$ for each nonempty source prefix | 12 | The prefix mitosis identity below |

For the varying cycle, $a_j$ denotes the AB path at the outgoing Y-slot after $j$ letters, with $a_0$ the outgoing path at the last row. Thus it has length two. For $0\le j\le n$ take the paths

$$U_j=a_{5+10j},\qquad V_j=a_{7+10j},\qquad W_j=a_{3+10j}.$$

Each $U_j$ is between the two cancelling pairs of its tag, $V_j$ is two letters later, and $W_j$ two earlier. In the groupoid $V_j=U_j\sigma(D)$ and $W_j=U_j\sigma(E)$. Define

$$P_j=U_0^{-1}U_j,\qquad D_j=V_0^{-1}V_j,\qquad E_j=W_0^{-1}W_j.$$

Then $P_j$ reads $\sigma(x_1\cdots x_j)$, while $D_j$ and $E_j$ are its conjugates by $\sigma(D)$ and $\sigma(E)$. Therefore $D_j=P_jE_j$ in the full group by §2. Each of the three terms is represented by just four edges, regardless of $j$. This is why the extra visits to the same group elements were included. The empty-prefix equation is automatic.

All tests are selected from the word before reading any permutation labels. There are $O(m)$ tests for $m$ occurrence rows. They are literally the same on the two graphs because the switch changes only two ordinary links in the last two word cycles. No step above sets a possibly nontrivial generator to the identity in the fundamental group.

## 5. Uniform linear correction

Write $d$ for normalized Hamming distance, $\ell(g)=d(g,1)$, and $\epsilon$ for the maximum error of all tests in §4, including triangles. Edge labels reverse by inversion. The repair may change all edges but keeps the permutation degree. The same formulas $a_j,b_i,d_i,q_i,R_x$ now denote products of the **observed** labels. Groupoid identities from §3 must be estimated, not assumed.

Choose $L\ge19$ bounding the fixed cycle lengths on both sides. Include the common wrap cycle, all private links, the entire concatenated switch cycle and all prepared word cycles except the varying one. Such an $L$ is fixed since only one input word varies. In particular the wrap length is twice the fixed number of prepared generators.

### A. From faces to the original letters

Propagation of $T_{XY}$ across an ordinary edge costs at most $2\epsilon$ by bi-invariance, using the two triangle defects. It costs at most $10\epsilon$ throughout a pair component. The triple-vertex identity is exact even for arbitrary data. Comparing source and target AC, replacing the two observed BC values by $b_i,d_i$ and replacing the incoming AB path by the previous source gives

$$d(a_j,a_{j-1}q_i)\le40\epsilon.$$

Each letter comparison adds at most $\epsilon$. Thus each step with its signed representative $R_x^{\pm1}$ costs at most $41\epsilon$. The product around any fixed cycle has error at most $41L\epsilon$. This also covers private links, with no accumulation along a chain of occurrences.

Inverse pairs in a prepared word evaluate exactly to 1 on these representatives. Each basis word therefore has defect at most $41L\epsilon$. Undoing the one correction in a conjugacy costs at most a second such term. In a fixed seed word undo at most $L$ correction pieces. Thus the seed, four doubling equations and conjugacies have defect at most

$$\tau=41L(L+1)\epsilon.$$

In the split case the $z^{-1}a$ equation also has defect at most $\tau$, by removing one Higman correction. The second split equation uses the other fixed correction. The joined repair leaves $z$ unchanged. To match the library presentation, assign the spare letter the measured $z$ in the joined case. For a joined word $(A C)(B D)$ after removing freely cancelling pads, $C,D$ are fixed corrections. Recover $AB$ by multiplying the word on the right by $D^{-1}(B^{-1}C^{-1}B)$. The total is at most three fixed-cycle errors. The library repair is applied with empty varying-input relator set and the full alphabet. The long relation has not entered this estimate.

### B. Bounded motion of all killed letters

For completeness we recall the amplification argument of the fixed-presentation proof in the H1 Switch library (Amplify.lean and Repair.lean). Let $v=\ell(R_y)$. Approximate conjugacy gives every seed generator motion at least $v-\tau$. Put $u=\max(0,v-\tau)$. On the diagonal action on $k$-tuples, relator errors are at most $k\tau$ and the fraction fixed by each generator is at most $(1-u)^k$. The obstruction in §2 forces $\delta\le k\tau$ or $\delta\le(1-u)^k$. If $u>0$ choose $k=\lfloor-\log(\delta)/u\rfloor+1$. The second alternative fails and $\delta u\le\tau(u-\log\delta)$. The zero case is immediate. Hence
$$v\le\tau+\tau(1-\log\delta)/\delta.$$

The same conjugacies give the upper bound $v+\tau$ on all other original names, including the substituted $D,E$ names. A doubling equation with error $\tau$ gives $\ell(v')\le2\ell(u')+\tau$ when $u'v'(u')^{-1}$ approximates $(v')^2$. Iterate three times. Split $z$ also has motion at most $v+\tau$. The following coefficient suffices for every letter replaced by the identity
$$C=15+8(1-\log\delta)/\delta.$$

Replace all names by identity except the $t_x$ and, on the joined side, $z$. Call the resulting letter tuple $R^*$. Every raw relation holds on it, including every varying word. This is a choice of **repair** inside finite symmetric groups. We have not asserted these killings as relations of the fundamental group.

### C. Uniform control of every intermediate position

Write $B_0=41+41L(L+1)C$ and $h=B_0\epsilon$. The observed recurrence evaluated with $R^*$ now costs at most $h$ per step. In each cycle start with its observed $a_0$ and substitute the exact $R^*$ products to obtain $a_j^*$. Products close. Fixed cycles cost at most $Lh$ at every position.

The raw varying input contains only killed names. Throughout it $a_j^*=a_0$. Consecutive positions differ by at most $h$. On the observed data we have $d(U_j,V_j),d(U_j,W_j)\le2h$. Therefore
$$d(P_j,D_j)\le4h,\qquad d(P_j,E_j)\le4h,\qquad d(D_j,P_jE_j)\le\epsilon.$$
The third bound is exactly the added 12-edge test. By comparing $P_j$ to $P_j^2$ via $D_j$ and $P_jE_j$ we get

$$d(U_0,U_j)=\ell(P_j)\le 8h+\epsilon.$$

The first checkpoint is five steps from the root. Every raw position lies within five steps of a checkpoint, including both ends and the empty source word. So every raw position costs at most $18h+\epsilon\le19h$, independent of word length. On each subsequent suffix piece the exact prefix resets to $a_0$ at its start. The corresponding 4-edge test bounds the observed reset error by $\epsilon$ and there are at most nine further steps within the piece. Its cost is at most $\epsilon+9h$. At the very end the root is the same path. We conclude on every cycle
$$d(a_j,a_j^*)\le Lh.$$

### D. Reconstruction of all edges

Use the exact transitions of the converse construction in §3. Retain measured $b_i$, set $d_i^*=R_x^{*\pm1}b_i$, put $a_j^*$ on the AB components and $a_j^* b_i$ on the AC components. Well-definedness at the targets follows from the exact recurrence. AB errors are at most $Lh+10\epsilon$. BC errors are at most $10\epsilon+\epsilon+C\tau\le h$. AC errors are at most $Lh+20\epsilon$ by using the source triple and transporting the BC and AC components. Inverting preserves the distances.

Retain a chosen spoke at each ordinary vertex and reconstruct the others from these transitions. Every spoke costs at most $Lh+20\epsilon$. On each ordinary edge the repaired value is the inverse left spoke times the right spoke for any common color. This is independent of the color, and the triangle equations hold exactly. Comparing with the original via one triangle gives the explicit bound
$$
\boxed{R_\infty\le A_0\epsilon,\qquad A_0=41+2LB_0.}
$$
Here $R_\infty$ is the infimum of the maximum edge change over all same-degree flat assignments. Conversely each added walk contracts and has at most 12 edges, so $\epsilon\le12R_\infty$ by telescoping against a flat assignment. The bound is for a family of checks. It does not imply that the path used to reconstruct each edge is itself homotopic to that edge. Section 1 forbids such a claim in general.

## 6. Turn the checks into ordinary triangles

For each additional walk attach a disk using the following **same** construction on both sides. It leaves the old complex induced. Number the cyclic visits $v_i$, for $0\le i<N$, where $N=4,8,12$. No two successive edges are reverses. The letter comparison uses distinct occurrences, a reset compares the root to a proper intermediate position, and the six paths of a nonempty mitosis test have distinct outgoing slots. Repeated visits to a color are allowed. Do not identify newly added vertices.

Introduce a collar $c_i$ at each edge $v_i v_{i+1}$ and an inner cycle $b'_i$. Add the four cyclic families of triangles
$$
(v_i,v_{i+1},c_i),\quad(c_i,v_{i+1},c_{i+1}),\quad
(c_i,c_{i+1},b'_i),\quad(b'_i,c_{i+1},b'_{i+1}).
$$
Triangulate the inner polygon by removing ears alternately from its two ends in cyclic order cut at zero. It has maximum polygon degree four including diagonals. The disk has $2N$ fresh vertices and $5N-2\le58$ faces. All freshly added edges involve a new vertex.

**Flag check.** No two different disks have adjacent new vertices. Each collar vertex sees exactly the two old endpoints of its edge. Adjacent collar vertices share exactly one old endpoint by absence of immediate reversal. Nonconsecutive collar vertices are not adjacent. A vertex in the inner polygon sees exactly two consecutive collar vertices and no old vertices. Two such inner vertices can have a collar neighbor in common only when consecutive. The inner polygon is a triangulated convex polygon with no internal vertices, so its graph has precisely the prescribed triangles and no four-clique. These observations exhaust the cliques involving any new vertex. They hold even when the boundary repeats vertices and regardless of extra old edges. The flag closure is the disk attachment along the original walk. Each null attachment wedges on one two-sphere up to homotopy, so the two enlarged spaces acquire the same number of spheres. The assertion is about null-homotopies in the old space, not embedded simple cycles.

**Triangle soundness on the enlarged complex.** Let $\eta$ be the largest triangle defect. On an unfolded disk its boundary holonomy has error at most the sum of the face errors. Choose a spanning tree of the embedded primal graph and gauge its edges to identity. The complementary dual edges form a tree rooted at the exterior face. Indeed a disconnected dual would give a separating boundary cycle in the primal tree, and the edge count follows from Euler’s formula. At each face the cost of the label dual to its parent edge is bounded by its face error plus the costs dual to its child edges. Induction toward the exterior and bi-invariance give the bound. This applies to every simple subdisk too. Repeated vertices are handled before identifying the boundary visits. Consequently the old score has $\epsilon\le58\eta$.

Apply §5 to the old graph, with edge cost $e\le58A_0\eta$. Each repaired boundary has trivial holonomy, since its walk contracts in the old complex. On each abstract disk use the spanning tree consisting of the first $N-1$ boundary edges, $v_i c_i$ and $c_i b'_i$ for every $i$. Keep the repaired boundary values on the tree and the original labels on its other edges. Integrate along the tree to get potentials, then define edge labels by potential differences. These are flat and agree also on the closing boundary edge. Distinct boundary visits need not have the same potential. Only edge labels have to agree after gluing, and all old labels already do.

Each remaining interior edge closes a simple tree cycle in the unfolded disk. Its original holonomy costs at most $58\eta$ by the subdisk estimate. At most eleven old tree edges have changed along the path. Thus the maximum cost of the full repair is at most

$$
\boxed{R_\infty^{\rm enlarged}\le 58(1+11A_0)\eta.}
$$

This furnishes a triangle-only linear estimate for the enlarged complexes. No constant depends on the varying word or permutation degree. The bound is deliberately loose.

Here is the direct calculation used in Lean. In tree gauge let the first $N-1$ outer edges cost at most $e$ and the radial edges be trivial. Across each nonclosing sector the four faces bound successive edges by $e+j\eta$ for $1\le j\le4$. For an inner chord of span $k$ the ear recursion gives $k(e+4\eta)+(k-1)\eta$. The closing chord has span $N-1$. Returning through the last sector adds at most $4\eta$, for a total of $(N-1)e+(5N-2)\eta$. At $e=0$ this bounds the original boundary discrepancy. For the extension use the gauge from the repaired boundary and unchanged radial labels.

### Stability of the decoder itself

Let $P$ be this particular deterministic repair, with the graph data and representatives fixed. For any two assignments $f,g$ at the same degree, write $d_\infty$ for maximum edgewise Hamming distance. The same map that satisfies the triangle bound also obeys

$$
\boxed{d_\infty(Pf,Pg)\le 13\,d_\infty(f,g).}
$$

Here the constant is absolute, even as the fixed short words and the seed vary. This bounds sensitivity to changing the input. It does not replace the larger constant multiplying the triangle defect.

Write $u=d_\infty(f,g)$. Reading an old transition costs $2u$, a signed representative $4u$. A projected prefix on any cycle has freely reduced length at most two. In the private and wrap cycles the surviving letters occur in inverse pairs. Projected conjugacies and padding do likewise. In the joined switch one additional $z^{-1}$ can remain pending while a padding pair is read. All letters of the raw varying relation disappear. Thus the repaired AB values vary by at most $10u$ including the initial path, BC by $6u$, and AC by $12u$. Retain B whenever available and C otherwise. Every spoke changes by at most $13u$. An ordinary edge recovered through B costs $2u$. If it uses C, at least one endpoint retains C and the other costs at most $7u$, so the bound is $8u$.

**Two possible prefix values up to short factors.** On a disk let $p_i$ be the product of repaired outer labels from the initial B to visit $i$. In a reset or checkpoint every four-edge block closes separately after repair. At odd visits the prefix is a retained B spoke. Halfway through a block it is an inverse AB transition at the common cycle root. Hence all prefixes change by at most $2u$.

For a comparison let $Y$ be the repaired signed row and $b_r$ its measured BC value at the start anchor. Write $s_v$ for the retained B spoke at $v$, $r'$ for the first representative, and $v_5,v_7$ for its two visits. For the eight visits in order, the prefixes are

$$
1,\ s_{P_R(r)},\ Y b_r,\ Y s_{P_L(r)},\ Y,\ Y s_{v_5},\ U,\ s_{v_7}.
$$

Here $U=Y b_{r'}$ on a positive occurrence and $U=b_{r'}$ on a negative one. In the negative case the reference is traversed forward and its repaired value cancels $Y$. On both inputs each prefix therefore has the form $H t$, where $H$ is consistently 1 or $Y$ and $t$ costs at most $2u$. A ratio of any two prefixes costs at most $8u$. Indeed equal leading factors cancel, and different factors cost at most $4u$ in addition to both tails. Every disk potential appends at most two radial edges. Consequently **all new edges cost at most $12u$**, including the inner diagonals. This proof does not require a bound on how many disks read one spoke.

Applying the triangle theorem at zero shows that $P$ fixes every flat labelling on the actual edges. Thus it is a retraction. For the cost $W(f)=d_\infty(f,Pf)$ and optimal same-degree cost $R_\infty(f)$ on the enlarged space,

$$
R_\infty(f)\le W(f)\le 14R_\infty(f).
$$

Compare with any flat $g$, use $Pg=g$, and take the infimum. The factor 14 concerns approximation of optimal repair. Both numerical factors are attained for this decoder.

**Sharpness for this formula.** Number the input letters from 1 to $p$. Take the stable letter $t$ of index $p+4$ and its positive row in the missing-letter pad $t t^{-1}$ of the first switch word on the joined cycle. Its projected prefix is $z^{-1}t$. Take an AC intermediate vertex of that Y slot. Its repaired A spoke reads the two initial AB spokes, four spokes for each reference, two spokes of the row's BC anchor, and the retained C spoke. These thirteen unoriented inputs are distinct. The first padded Higman word supplies both positive references in distinct rows, since neither letter occurs in it before padding. The references thus precede the chosen row, the outgoing Y root is a different vertex, and the AC intermediate is private. Compare the identity assignment with one placing a different disjoint transposition on each of these spokes in degree 26. Use identity on every other edge, including the fresh ones. The input distance is $1/13$ and the chosen output changes by 1. Thus this decoder attains 13. For the second factor work instead in degree 28 and put a fourteenth disjoint transposition on the target A spoke itself. It is absent from the thirteen inputs to its own reconstructed value. The discrepancy there now moves every point, so $W(f)=1$. The flat identity assignment costs $1/14$, while the proved upper bound on $W$ gives $R_\infty(f)\ge 1/14$. Thus the ratio 14 is attained as well. These are worst cases for the specified rule. Other rules could do better.

## 7. Euclidean realization with unchanged old geometry

We use closed diameter thresholds. Start with the old binary blocks, with squared norms 1796. The three color points have initial coordinates $38e_c$. An ordinary point has initial coordinate 6 for a demanded color, 3 otherwise. The colors have a common block of width 114. Each unchanged ordinary edge has its dot product raised to 228 by its own shared block. Each of the four rectangle pairs is first raised to 114, then two moving blocks of width 114 raise the active two to 228. The same widths and left endpoints are used on the other side, switching only the two right endpoints. Separate pads complete the norms. Every ordinary private pad has at least $1796-108-4\cdot228-114=662$ unit coordinates. The pads remain identical across the switch.

For a new collar point on the old spoke from color $X$ to ordinary point $v$, give it initial coordinate 6 at $X$, plus 3 at $A$ if $X\ne A$, zero elsewhere. Let $p$ be its initial product with $v$. Then $36\le p\le54$. Give it amplitude $1/3$ in the **first** $3(228-p)\le576$ coordinates of the old private pad of $v$. Give an inner polygon point initial coordinates $(3,0,0)$ and no old pad. All other old coordinates of the added points are zero.

The new collar point has product 228 with exactly its designated color and owner among old points. Every other old product is at most 114. Every new point has product 114 or 228 with $A$. New points have initial squared norm at most 45. Two distinct new points have product at most $45+576/9=109$ before adding their fresh blocks, even if arbitrarily many collars use the same owner.

Raise each required new-to-new edge to product 228 in its own block of amplitude $1/3$ on both endpoints, using $9(228-p')$ coordinates for starting product $p'$. These counts are integers. New-to-new degree is at most six, hence the squared norm spent is at most $109+6\cdot228<1796$. Complete each point with its own new amplitude-$1/3$ pad. This construction is rational and common to the two clouds. Append zeros to the old points in all fresh coordinates.

Products 228 and 114 mean distances 56 and 58 respectively. All other off-diagonal products are below 114. We have the prescribed flag complex on $[56,58)$ and a cone on $A$ thereafter. Below 56 all points are isolated. No new point uses either moving block. Thus precisely two right points move and precisely four distances exchange, with a 56 and a 58 exchanged in each affected row. This gives identical per-label distance multisets and identical point counts. Under fixed matching these edit counts are minimal. The graph of changed entries has no degree-one vertex if each row multiset is fixed. With at most three edges its only nonempty possibility is a triangle. At the endpoints of any changed edge its new value must equal each of the two other old incident values. Those two coincide, so the opposite vertex cannot change either of them. A single moved point would give only a star.

### Exact compression

An old private pad can cease to be homogeneous after attaching collars. Split it at all reused prefix lengths. Each subblock then has identical columns across both entire point lists, including the new points. A set of $w$ identical columns can be replaced by at most four scaled copies whose squared integer coefficients sum to $w$. This preserves the **joint** Gram matrix. Coefficients still have denominator dividing 3. See packing.py. The finite replays check the width recovery, each reused overlap and each mixed amplitude. They do not materialize dense matrices with billions of columns.

### Optional logarithmic variant

The next construction combines a checked coding lemma with a written coloring argument. Keep all color, palette and moving coordinates exact. Protect the union of the ordinary edges on both sides including the entire switch rectangle. The goal is to keep protected lengths and threshold regimes, while allowing the stationary nonedge lengths to change. Treat a subblock as a single stationary block with a fixed four-square vector and a scalar multiplier for each member. Give orthogonal families to the following three types.

1. Old ordinary pair blocks. Conflict when two supports meet or have endpoints adjacent in the protected old graph. Its maximum degree is four, so the conflict degree is bounded.
2. Fresh edge and private blocks on new vertices. The corresponding graph has degree at most six. The same argument applies.
3. All old private pads, including those with no collar. An unused pad is one subblock. A used pad has cutoffs among 576, 549 and 522. At a fixed owner only one of 549 and 522 can occur because its A-coordinate is fixed. Index these by the ordinary owner. Within an owner distinguish the at most three subblocks by index. Two distinct owners conflict if their original vertices are a protected pair or their collars are adjacent. The only possible new-to-old ownership edges join a collar to its own owner. A collar-to-collar contact between distinct owners occurs across a shared color at successive boundary edges of a test.

For type 3 give each anchor owner its own color. These are the two P vertices of each first letter representative, the Y root of the varying cycle, and the three Y positions at the initial tag. Their count is at most $2g+4$ for $g$ prepared generators, fixed across the family. A remaining P vertex occurs in only its own comparison. A remaining Y vertex occurs in at most one reset and at most one mitosis comparison, since different nonzero tag positions are disjoint. Each such visit creates at most two new neighboring owners. Thus the residual conflict graph on owners has degree at most $4+4=8$. Greedy coloring and the subblock index use a bounded palette. The replay checks this bound.

Within each block color use a rational unit code with pairwise correlations at most $1/400$. Here is an exact weighted count from [Code.lean](../../formal/signature-lifting-switch-review/Code.lean). For $B$ blocks put $d=\lfloor\log_2(B+2)\rfloor$ and choose the first power of four $\ell$ strictly above $400d$. On the alphabet of 4096 symbols give a pair of words weight $4^h$, where $h$ counts equal positions. Against one word the total weight over all candidates is $4099^\ell$. Put $t=\lfloor\ell/400\rfloor+1$. Since $4099^{400}\le2\cdot4096^{400}$ and $B<2^t$, we obtain $B4099^\ell<4096^\ell4^t$. Some candidate therefore has fewer than $t$ matches with every word already chosen. Greedy extension works. Use one standard basis vector per position scaled by $1/\sqrt{\ell}$. This is rational and uses at most $6{,}553{,}600d$ dimensions per channel. Tensor each four-square block with its code in the space of its color.

At a vertex or protected pair, no two different contributing blocks in the same color can meet. Hence all norms and protected products are exact. At any unprotected pair, shared contributions still agree, and Cauchy–Schwarz bounds the extra product by $1796/400<5$. This includes the case of nonadjacent collars sharing an old pad. The previous upper bound of 109 leaves the required strict margin below 114. Colors never receive these codes. The difference between the two outputs is still precisely the same four exchanges. All points are mutually separated by at least 56 and within 58 of $A$. Volume comparison of disjoint open radius-28 balls inside a ball of radius 86 gives $N\le(86/28)^d$. Thus the order is optimal under these metric restrictions. This is a dimension-order argument, not a performance claim for the tested instances.

## 8. What is still undecidable

### Fundamental group identification

First work on the original plateau before attaching any disks. The path calculation of §3 gives a direct presentation. For clarity, eliminate each ordinary edge by one of its triangles. Its other triangles say the two-color transitions agree across that edge. At each ordinary vertex retain one arbitrary spoke and change the others to transitions. At a triple vertex this introduces precisely $T_{AB}T_{BC}=T_{AC}$. The retained ordinary spokes form a forest meeting each ordinary vertex once, so contracting them leaves three color vertices. There is now one transition edge per pair component. Duplicate triple identities at the two ends of a direct edge correspond to the same face after the redundant comparison there is removed. More intrinsically the three closed stars of the colors give the completed nerve description in the next paragraph.

Each pair intersection has path components and the triple intersection has only direct edges and isolated junctions. The stars cover the whole complex since every positive pair lies in a triangle. The completed nerve theorem [Fernández–Minian, Corollary 3.10](https://arxiv.org/pdf/1801.07235#page=8) gives a homotopy equivalence with the three-vertex cell complex having one edge for each pair component and one face per triple component. In that complex eliminate one AC value per slot by its source face. Use $d_i=q_i b_i$. There is one remaining recurrence per slot. Around each cycle eliminate all but one AB path using those recurrences. This leaves its word relation. Of the $m$ free BC paths and one free AB path per cycle, contract one of each to a tree. Thus if there are $v$ variable cycles the extra circle count is $m+v-2$.

Along each generator chain eliminate all but the first occurrence using private relations. The common wrap word then freely cancels, adding one sphere. The $h$ inverse basis copies give $h$ more spheres, with $h$ the number of basis words. Undoing padding and multiplying attaching words by already retained relators are homotopies of attaching maps in the complex with the retained cells. Single-occurrence eliminations are performed by first substituting in other attaching maps and then collapsing the defining cell and edge. This identifies the earlier switch presentation complex with the specified extra circles and spheres. In particular the split side has exactly one more extra circle than the joined side. These arguments establish the space comparison separately from the direct proof of nullity.

### The decision reduction

In the split group $z=a=b$ and the equation $aba^{-1}=b^2$ forces $b=1$. The other Higman generators and every original input generator die. In the joined group the same killing follows if $w=1$ in $H$, since $a=y=1$. In either of these cases the remaining $t_x$ are free, and the joined group additionally retains $z$ free. The extra split circle compensates for this.

If $w\ne1$ in $H$, every named input is infinite order by §2. Amalgamate along the infinite cyclic group generated by $y$ and the Higman generator $a$. Then add the stable letters for the conjugacies and for $z^{-1}az=b$ by HNN extensions between infinite cyclic groups. The normal form theorems give embeddings at each step. The Higman group is infinite with no nontrivial finite quotient and its standard presentation complex is acyclic, as recorded by [Bridson, Proposition 1.7](https://arxiv.org/pdf/0810.0390#page=6). The input embedding also has a separate Lean proof in H1Methods.Switch.Separation. Hence $y$ survives in the joined group, but dies in all its finite images. The seed survives too. The joined group is non-sofic, since a sofic group passes its finite approximation property to subgroups. The split group is free and sofic.

The four-edge loop $B,P_R,C,P_L,B$ in the row of the initial positive $y$ represents $q_i=y$. It contracts exactly when $w=1$ in $H$. All new disks are attached along null-homotopic loops, so this remains true after the addition. This yields a direct decision problem on a specified four-edge loop with uniformly correctable triangle constraints. Likewise the existence of a fixed path substitution as in §1 is undecidable on this joined family. On the free branch the section construction of §1 works for the original and enlarged complexes. On the other branch §1 rules out any such substitution.

### Persistence comparison

Collapse the acyclic Higman subcomplex in the presentation-cell model. After collapse each conjugacy eliminates one original input generator. All input relators then attach trivially. The two split switch words kill $z$ and add one sphere. The joined switch word cancels and adds one sphere while retaining $z$. The resulting wedges agree since the free circle counts compensate. The collapse is always an integral homology equivalence. When the Higman image in the fundamental group is trivial it is also a homotopy equivalence. Indeed it induces an isomorphism on fundamental groups, and upstairs collapses a disjoint union of copies of the acyclic subcomplex, one at each lift. Relative cellular homology or the long exact sequence gives a homology equivalence on the simply connected universal covers. Apply the homological Whitehead theorem there and then Whitehead downstairs. The common null disks add the same spheres on the two sides. For an explicit count let $p$ be the number of named inputs including the marker, $R$ the number of input relators including the varying one, $h$ the number of basis words and $d$ the number of disks. There are $m-(2p+3)$ private link cycles, one wrap and $2h+R+1$ prepared cycles on the joined side. Since $h=p+3$, after collapse both wedges have $2m+R+p+3$ circles and $h+R+2+d$ two-spheres. Their Euler characteristic is $3-2m+d$.

Thus the plateau spaces have the same integral homology, and are homotopy equivalent when $w=1$. When $w\ne1$ their fundamental groups cannot be isomorphic. With the common vertex count and cone cutoff the persistence modules of homology agree. Replace the stages at and after 58 by a point and collapse a spanning tree in each plateau to the basepoint, keeping the discrete stages. These quotient maps form natural objectwise homotopy equivalences. On the trivial branch a based homotopy equivalence between the middle spaces now gives naturally weakly equivalent diagrams. A shift-one interleaving always exists using the identity between discrete stages, constant maps to the middle basepoint and the unique maps to a point. A shift below one would keep 56 and both successive shifts in the same plateau, forcing an isomorphism of fundamental groups by naturality and the composition laws. The argument applies after passage to the homotopy category for weak replacements. This is the original $0$ versus $1$ argument with the additional spheres on both sides, in the sense of [Blumberg–Lesnick](https://arxiv.org/abs/1705.01690).

## 9. Interpretation and open checks

The key distinction is between constraints that **test** a finite assignment and word formulas that **output** its correction. Finite-image invisibility can justify a decoder and still forbid using its defining paths as contractible faces. The three conjugate prefix measurements exploit a relation true in the full group instead. The same relation is detected with a bounded number of edge reads even for long words. Compare the general stability frameworks of [Chapman–Lubotzky](https://arxiv.org/abs/2310.17474) and [Chapman–Peled](https://arxiv.org/abs/2509.21566). The present guarantee prices the worst edge and worst triangle in the same degree.

The qualitative kernel result of [Moravec, Proposition 5.3](https://arxiv.org/pdf/2608.21817#page=15) is particularly close to the algebraic motivation. The statement here specifies a single degree-preserving decoder and short null tests on a growing family. General realization of finitely presented groups by Euclidean Rips complexes is already known from [Adamaszek, Frick and Vakili](https://arxiv.org/abs/1602.04131). The combination of the quantitative estimate, prescribed distance switch and undecidability is the candidate contribution. See the prior-art comparison. Priority is unestablished. No assertion is made that the disks preserve the individual old homotopy types, that the same theorem holds for mean errors, or that the sign-code order bound yields smaller coordinates at current test sizes.

## 10. Evidence from the replay

The large drift case used 1,024 source letters and 10,249 raw input letters. The original graph had 1,697,080 triangles per side. In the earlier disjoint-transposition construction, the worst face missed 4 out of 20,496 swaps. One of the new 12-edge tests missed 20,480 of them. This observed discrepancy is $1280/1281$. It gives a lower bound of $(1280/1281)/58$ on the largest triangle defect of **any** extension of that assignment to the disk, by the disk inequality. These are deliberately bad data, not the outputs of an optimization heuristic.

A separate geometric instance used 256 source letters. From 186,147 original points, adding 8,517 disks gave 320,323 points on each side. The link check counted 318,406 added triangles and found no tetrahedra. Packing the joint coordinate blocks reduced the dimension from 1,806,827,094 to 2,669,464, with denominator dividing three. This instance tests the exact rational construction. The optional logarithmic improvement is analytical.

The replay covers seven paired inputs, six geometric pairs and 303 nonabelian disk trials. The local conjugation model used the symmetric group on three letters acting on two copies of its underlying six-element set. The resulting 36-point permutations caught a deliberately reversed conjugate. The finite runs use test presentations, including a small partial product table. They check the implementation and the identities rather than the external existence hypotheses.

The supplement checks 377 theorems among 571 named declarations across 16 Lean modules. Its main theorem, **Switch.Quantitative.repair**, constructs a flat assignment and proves the triangle guarantee from a typed schedule and seed obstruction. **sensitivity** proves the absolute constant 13 on the same map without the seed assumption. **benchmark** proves the factor 14. The decoder uses explicit products in a fixed degree. The schedule records a slot permutation, signed labels, fixed cycle traces, a stack of length at most two and coverage of positions. The compiler proves the incidence layout from that permutation. The stack checks do not assume a solution or a numerical error estimate.

The separate **check words** replay tests 85 signed inputs through length three, covering 170 layouts, 128,950 rows, 127,335 comparisons, 1,211 resets and 228 checkpoint tests. The **sharpness** replay uses a toy instance to exercise the two disjoint-transposition witnesses. The replay checks 126,000 old edges and 1,496 disks in each trial. At degree 26 the maximum input change is $1/13$, the old output changes by 1 and the new edges by at most $6/13$. At degree 28 the input change is $1/14$, the output changes by $13/14$ and its residual at the target is 1. Even on the toy seed the finite Higman argument forces the target formula for every flat assignment, so comparison with the 13 input spokes gives the lower bound $1/14$. The sharpness arguments are written proofs. These finite tests also check implementation conventions on small presentations without the external obstruction.

**Formal boundary.** The supplement does not prove that every run of the Python word compiler produces a valid schedule. Nor does it identify the geometric Rips filtration in Lean with the entire algebraic reduction. In particular, the theorem about the old nerve, descent through the disk attachments, the comparison of the spaces and the instantiation of the logarithmic coloring remain written arguments. The preprint inequality, incidence counts, geometric model and hard source are external. Three independent model reviews checked the preceding draft by subject. They are not human peer review. The new sensitivity and sharpness extension postdates those reviews.

---

*Working note adapted for the public archive. Local links or replay directions may have been omitted. Historical checks refer to the original study. See the [edition guide](../../VERIFY.md) for available replays.*

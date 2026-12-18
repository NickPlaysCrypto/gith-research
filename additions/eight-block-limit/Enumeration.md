# Reconstructing the two nine-row searches

[David S. Newman’s question](https://mathoverflow.net/questions/151173) asks about an infinite signed product. Remove the initial factor $X^9$. Use nine rows

$$
F_k(X)=\sum_{j\ge0}e_{k,j}X^{kj},\quad e_{k,0}=1,\quad e_{k,j}\in\{-1,1\}.
$$

A node at depth $d$ assigns every sign with $kj\le d$. Every coefficient of the product through $d$ must lie in $\{-1,0,1\}$. The two searches below use the same depth limit 126. They have different roots and overlap. Their counts must be kept separate.

## A direct enumeration rule

Store the coefficients of $F_k\cdots F_9$ as $P_{k,d}$. Start each product at constant coefficient 1 and take the empty product to be 1. For each new degree $d$, choose both signs for every row dividing $d$. Compute downwards from $k=9$ to 1 using

$$
P_{k,d}=P_{k+1,d}+\sum_{j=1}^{\lfloor d/k\rfloor}e_{k,j}P_{k+1,d-kj}.
$$

Visit each admissible child exactly once, stopping at depth 126 or when there are no children. Count the initial node as one visit. Require $|P_{1,d}|\le1$ at each step. Later terms cannot change a failed coefficient.

## At least eight short blocks

In row $k$, a block of length $t$ permits either repetition or sign reversal on each successive block. Its multiplier is necessarily $e_{k,t}$. When appending the sign at row index $j$, retain a previously possible length $t<j$ precisely if $e_{k,j}=e_{k,t}e_{k,j-t}$. Also allow $t=j$. Longer untested lengths cannot improve the current minimum. A row with only its constant term has minimum one.

Retain a child when the sum of the eight smallest current minima is at most 34. This is a lower bound on the cost of any eventual choice of eight rows. It cannot decrease as more signs are fixed. Substituting $-X$ for $X$ preserves flatness and block lengths, so fix $e_{1,1}=1$. Start at depth zero.

The replay visited **1,525,220,966** nodes and reached depth **82**. There was no flat prefix of depth 83 in this family. The argument about the minimum concerns the block condition alone. It makes no prediction about the remaining flatness constraints.

## Free continuation of a fixed prefix

Use the signs from NPC-MATH-000000072 through degree 60. The lines below are in row order, starting at multiplicity one. The constant terms are omitted.

```text
+--+--+--+--+++-++-++-+--+-++--+--++-++---+--++---++++-++---
+++++++++++++++++++++++++--++-
-+-+-+-+-+-+-+-+--+-
+++++++++++++-+
+++++++++++-
-+-+-+-+++
+++++++-
-+-+-++
++++++
```

Start at this single node of depth 60. Apply no block test or further normalization. For a second implementation, write each row as its fixed prefix plus a tail of order at least 61. Products with three tails start at degree 183 or later. Through 126, sum the fixed product, the nine single-tail contributions and the 36 two-tail contributions. Precompute the fixed products with the appropriate one or two rows omitted.

The replay visited **479,899,828** nodes, including **8,241** at depth 112. None reached depth 113. Thus the obstruction covers arbitrary subsequent signs extending these specific nine prefixes. A different prefix remains possible.

The figures are computational. The separate arithmetic lemmas cover the degree bound and two inequalities used in pruning. They do not certify enumeration completeness.


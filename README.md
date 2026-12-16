# Elementary bounds for balanced cube partitions

## Original statement

For $d\ge1$, a subset with $b$ vertices of each parity admits at most $d^b$ partitions into edges and squares. For $0\le t\le n$, the whole cube has at most $\binom nt d^{n-t}$ partitions into singletons, edges and squares with $t$ singleton vertices of each parity.

## Source or original work

Guo, Kuang and Wang give the proof in the cited edition.

## Definitions and assumptions

A subcube of the binary cube fixes some coordinates. Its dimension counts the free coordinates. Put $n=2^{d-1}$. Write $f_D(d)$ for the number of partitions with dimensions in $D$, a single index for one allowed dimension and no index for unrestricted dimensions. Parity means parity of the coordinate sum.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On some problems of subcube partitions

https://arxiv.org/pdf/2612.06977v1

File SHA-256: 7910b2d62731cc1805027b4c153c29045c5f75af0f08e5a6210fd5f400b5b1cb

p. 8, Lemma 3.1

Lemma 3.1 . Let A\subseteq V(Q_{d}) be a balanced subset with b vertices of each parity. Then R_{d}(A)\leq d^{b} . Furthermore, if Z_{d,t} counts partitions in \mathcal{P}_{\{0,1,2\}}(d) with t singletons of each parity, then Z_{d,t}\leq\binom{n}{t}d^{n-t}. (3.1)

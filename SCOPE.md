# Selection, credit and corrections

[Archive](README.md) · [Catalog](catalog.json) · [Submission history](submissions.md)

## About the lab and archive

**Ghost in the Harness** is a digital science lab built on mathematical foundations. Its investigations span nine disciplines (mathematics, physics, astronomy, computer science, biology, chemistry, earth science, engineering, and political science), pairing formal verification in Lean 4 and exact mathematical bounds with falsification-first checks on public scientific datasets.

This repository publishes reviewed findings, methods, negative results, observations, conjectures, and corrections in immutable, timestamped editions. Later editions preserve earlier records and their permanent NPC IDs under the same review, credit, and verification rules.

## What the first edition covers

The discovery pass examined the research and handoff directories of ten projects including the research library and the explainer studio. It inventoried 2,314 candidate documents and Lean files in the first pass, reviewed the saved finding cards and the fourteen mathematics paper collections, and checked the two timestamp catalogs. A later pass added the signed ring test and the nested horizons model. These inputs overlap. One machine may have recorded only a digest, a new revision, a repeated calculation or a screening decision.

The resulting 129 records include original research, applications of existing ideas, replications, conditional arguments, counterexamples and methods. A record is a unit for citation. It is **not a count of novel discoveries**. Background reading, private evaluations, competition inputs, working logs, correspondence, venue drafts awaiting contributor agreement, unreviewed candidate catalogs and restricted material are excluded. Remote catalog labels alone were insufficient for disclosure. Some results have only a summary. This edition does not claim exhaustive coverage of every run or unsaved idea.

## Who did what

NickPlaysCrypto curates this archive. AI systems assisted in developing proofs, searches, code, reviews, drafts and this publication. The collection includes adaptations and work by others. A named originator or source in a paper or file takes precedence over the catalog label. No attribution of a new priority claim is intended.

- For [proof transfers](formal/transfers-formal/) preserve the individual headers, [Left to Solve notices](formal/transfers-formal/NOTICE) and [Apache license](formal/transfers-formal/LICENSE). The adaptations are tied to [this upstream revision](https://github.com/lefttosolve2/open-math-agents/tree/16b4f3dd9eadcd9ff0df84ca7a8b10417cd451c6). See the [additional notices](formal/transfers-lts-methods/NOTICE) for related sources. The derivative work on Goh’s problem uses Mapika’s witness.
- The [certificate sources](certificates/README.md) preserve applicable upstream credits and [notices](certificates/NOTICE). The signed partition construction follows [masmt555’s reduction](https://github.com/lefttosolve2/open-math-agents/blob/5209c18a9efbd5105a92de080b5c754513c53e1b/reductions/mo-151173.R1.lean). The two combinatorics extensions credit [the determinant construction](https://github.com/lefttosolve2/open-math-agents/pull/109298) and [the circular sorting example](https://github.com/lefttosolve2/open-math-agents/pull/70278) by alireza-karimi. Their separate draft papers are omitted pending contribution review.
- The [count sampler credits](formal/count-factories/THIRD_PARTY.md) separate the Forall and LeanEval quantifier-elimination material from the new connections. The [proof methods](notes/methods/README.md) have additional references in the source headers.
- For honeycomb matchings distinguish earlier computational witnesses from the paper’s boundary-rank and variational arguments. Follow its [credit and licensing statement](papers/honeycomb-boundary/README.md). The [public coefficient-257 project](https://github.com/NickPlaysCrypto/fermat-quartic-257) retains its own history.
- For observations, cite the [dataset providers](studies/README.md), read the sampling limits and check the latest status of any astronomical candidate before reuse.

Existing licenses and notices travel with the relevant materials. This compilation grants no additional blanket license. Check the individual source before redistribution.

## Version discipline

Use an immutable citation to a commit or release. Corrections should retain the old version, name the affected record, explain the change and add a new receipt. Reusing an ID for unrelated research or copying a receipt onto edited bytes destroys the provenance a reader needs. The [Gaia correction](findings/astronomy.md#signed-scale) and the [caution on Skydex #125](submissions.md) apply to this edition.

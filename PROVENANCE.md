# Provenance

## Mizar source

The Mizar Mathematical Library is
[MizarSystem/MML](https://github.com/MizarSystem/MML.git)
at revision `047822c4d814630b28eec8ca6b455e9eb912d5ff` (commit date
2012-03-17; Mizar 7.13.01 / MML 4.181.1147). Palomar cannot preserve
git submodules, so this repository vendors a used-module slice as
ordinary files under [`vendor/mml/`](vendor/mml):

- [`vendor/mml/hidden.miz`](vendor/mml/hidden.miz)
- the 368 articles listed in `mizarccl_translation_order.yaml`

Pin: [`vendor/MML_PIN`](vendor/MML_PIN). See `vendor/README.md`.

The first translated article is `TARSKI`
([`vendor/mml/tarski.miz`](vendor/mml/tarski.miz);
[upstream](https://github.com/MizarSystem/MML/blob/047822c4d814630b28eec8ca6b455e9eb912d5ff/mml/tarski.miz)).
Andrzej Trybulec, *Tarski Grothendieck Set Theory*, received
1 January 1989. Copyright Association of Mizar Users. Those
`.miz` files stay under GPL-3.0-or-later or CC-BY-SA-3.0
(`doc/COPYING.*`). The repository snapshot, including the Lean
translation and the vendored Mizar articles, is released under the GNU
General Public License, version 3 (`GPL-3.0`, `LICENSE`). GPL version 3
is one of the licences offered by the Association of Mizar Users.

This repository does not run the Mizar checker. The Lean translation queue
is `mizarccl_translation_order.yaml`. A full local MML clone may be
placed at `vendor/MML` (gitignored) to regenerate the queue.

## Lean translation

`MizarCCL/HIDDEN.lean` defines `TarskiSet` (Aczel quotient).
`MizarCCL/TARSKI.lean` is the Lean translation of `tarski.miz`.
No Mathlib is used.

All 368 articles of the YELLOW*/WAYBEL* closure are translated, and
every Mizar-labelled item has a proved Lean counterpart, with the
adaptations noted below. Coverage is
distinct from fidelity to the Mizar statements. The Lean adaptation of
`TARSKI:3` is stated across Lean universes: it proves clauses (i)–(ii)
and that every set of the lower universe appears in the universe object
through the lift, and it omits the power-set witness clause (iii) and
the inaccessibility clause (iv) of the Mizar axiom. `ZFMISC_1:112` is
adapted in the same way. Later theorems whose Mizar proofs used the
omitted clauses, such as Zermelo's well-ordering theorem
(`WELLORD2:17`, `WELLSET1:6`), keep their Mizar statements and are
proved by alternative arguments, noted in their docstrings.

The adapted `TARSKI:3` statement and the laws `TARSKI.ulift_eq_iff` and
`TARSKI.ulift_mem_iff`, which characterize the universe lift as an
equality-reflecting, membership-preserving embedding, are library-level
results. `Challenge.lean` / `Solution.lean` present a curated sample of
eight continuous-lattice theorems. Besides those eight,
`comparator.json` checks 20 foundational supporting theorems:
`PreSet.equiv_refl`, `PreSet.equiv_symm`, `PreSet.equiv_trans`,
`TarskiSet.sound`, `TARSKI.singletonPre_equiv`, `TARSKI.upairPre_equiv`,
`TARSKI.unionPre_equiv`, `XBOOLE_0.sch_separation`,
`XBOOLE_0.empty_exists`, `XBOOLE_0.def4`, `ZFMISC_1.boolPre_equiv`,
`RELAT_1.sch_RelExistence`, `RELAT_1.dom_iff`, `FUNCT_1.sch_Lambda`,
`ORDINAL1.sch_OrdinalMin`, `ORDINAL1.omega_hex`, `CARD_1.card_exists`,
`AXIOMS.sep_iff`, `CLASSES1.sep_exists`, and `CLASSES1.tcSeq_exists`.

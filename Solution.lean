module

meta import Lean.Elab.Command
meta import Lean.ReducibilityAttrs

public import MizarCCL.WAYBEL_4
public import MizarCCL.WAYBEL14
public import MizarCCL.WAYBEL15
public import MizarCCL.WAYBEL19
public import MizarCCL.WAYBEL25
public import MizarCCL.WAYBEL27
public import MizarCCL.WAYBEL29

/-!
# Solutions to the Palomar Challenge

Re-exports the eight headline theorems of the Compendium of Continuous Lattices
(and the supporting theorems referenced by inlined definitions) from `MizarCCL`
with complete, `sorry`-free proofs.
-/

@[expose] public section

-- Align only the elaborator annotation of the two matcher auxiliaries with Challenge.
-- Their kernel definitions remain unchanged and are checked by Comparator.
run_cmd do
  for n in ["TARSKI.unionPre.match_3", "ZFMISC_1.boolPre.match_3"] do
    Lean.setReducibilityStatus n.toName .reducible

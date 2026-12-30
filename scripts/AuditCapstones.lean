module

import Lean
import all MizarCCL.Capstone.Domains

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let names : List Name := [`MizarCCL.Capstone.domain_Sets, `MizarCCL.Capstone.domain_RelationsAndFunctions, `MizarCCL.Capstone.domain_FiniteSequences, `MizarCCL.Capstone.domain_OrdinalsAndCardinals, `MizarCCL.Capstone.domain_LogicAndDiscreteStructures, `MizarCCL.Capstone.domain_Numbers, `MizarCCL.Capstone.domain_Analysis, `MizarCCL.Capstone.domain_Algebra, `MizarCCL.Capstone.domain_LinearSpaces, `MizarCCL.Capstone.domain_Orders, `MizarCCL.Capstone.domain_WayBelow, `MizarCCL.Capstone.domain_ContinuousLattices, `MizarCCL.Capstone.domain_GeneralTopology, `MizarCCL.Capstone.domain_MetricAndRealTopology, `MizarCCL.Capstone.domain_Categories]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for n in names do
    let some ci := env.find? n | throwError s!"Missing capstone: {n}"
    unless ci.isTheorem do
      throwError s!"Capstone is not a theorem: {n}"
    let axs ← Lean.collectAxioms n
    let bad := axs.filter (fun a => !allowed.contains a)
    unless bad.isEmpty do
      throwError s!"Capstone {n} uses disallowed axioms: {bad.toList}"
    logInfo m!"{n}: {axs.toList}"
  logInfo m!"Audited {names.length} capstones."

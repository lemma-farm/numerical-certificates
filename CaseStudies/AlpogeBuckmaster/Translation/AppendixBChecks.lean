import Claims
import Translation.EnclosureChecks

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open Breakdown Breakdown.CertCell Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation

/-- Assemble the Appendix B statement on the tuple checked by all branches. -/
theorem EnclosureChecks.passes {I : Inputs} (h : EnclosureChecks I.D I.X I.N I.B)
    (cell : Breakdown.CertCell.CellHypothesis I.D I.X I.R I.T I.N.globalError)
    (entry : CellLayerEntryConditions I.D I.R I.T I.N.globalError I.Y)
    (scalar : CertificateClauses I.D.cert)
    (offset : IsOffsetExpansionEntry I.D I.B.profile I.B.pressure I.B.adjointFields I.B.offset)
    (defect : ∀ j ∈ I.D.cert.adjointSet, AdjointDefect.AdjointDefectBounded I.D.cert j (I.B.adjointDefect j)) :
    Passes I :=
  { cell := cell
    shape_valueSets := h.reduction.base.shape_valueSets
    entry_conditions := entry
    enclosure_numbers := h.enclosure_numbers
    coerciveL2_ge := h.reduction.base.coerciveL2_ge
    coercivePin_ge := h.reduction.base.coercivePin_ge
    certificate := scalar
    instantiation := h.reduction.base.instantiation
    offset_expansion := offset
    shift_numbers := h.reduction.base.shift_numbers
    frozen_form := h.reduction.base.frozen_form
    adjoint_quadratic := h.reduction.adjoint_quadratic
    adjoint_links := h.reduction.base.adjoint_links
    potential_entries := h.reduction.base.potential_entries
    adjoint_defect := defect }

end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative

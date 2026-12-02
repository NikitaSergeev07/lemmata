module

public import Lemmata.ApproxLimitsLP.Statement
public import Lemmata.ApproxLimitsLP.Proof.Cut
public import Lemmata.ApproxLimitsLP.Proof.SDP

public section

namespace Lemmata.ApproxLimitsLP

open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

-- DOCS_BEGIN_MAIN
theorem dilate_slack : DilateSlack := fun w b v ρ hρ =>
  ⟨smul_halfspaces w b hρ, Proof.dilate_slack w b v ρ hρ,
    (Proof.dilate_slack w b v ρ hρ).le.trans (lpRank_bounds _).1,
    (lpRank_bounds _).2.trans
      (add_le_add_left (Proof.dilate_slack w b v ρ hρ).ge 1)⟩

theorem xc_cor_self_dilate : XcCorSelfDilate := fun ρ hρ k hk =>
  natCast_lt_of_forall_le (fun r hr => sub_le_iff_le_add.mpr (Proof.xcPair_cor_self ρ hρ r hr)) k
    (lt_sub_iff_add_lt.mpr hk)

theorem xc_cut_dilate : XcCutDilate := fun ρ hρ hV k hk =>
  natCast_lt_of_forall_le (fun r hr => sub_le_iff_le_add.mpr (Proof.xcPair_cut ρ hρ hV r hr)) k
    (lt_sub_iff_add_lt.mpr hk)

theorem clique_encoding : CliqueEncoding := fun S G => Proof.clique_encoding S G

theorem cliqueOuter_subset : CliqueOuterSubset :=
  ⟨corPolytope_subset_cliqueOuter, Proof.cliqueOuter_subset⟩

theorem clique_trivial_ef : CliqueTrivialEF :=
  ⟨corPolytope_subset_unitBox, unitBox_subset_smul_cliqueOuter, xc_unitBox⟩

theorem clique_inapprox : CliqueInapprox := fun ρ hρ k hk =>
  natCast_lt_of_forall_le (fun r hr => sub_le_iff_le_add.mpr (Proof.xcPair_clique ρ hρ r hr)) k
    (lt_sub_iff_add_lt.mpr hk)

theorem spectrahedron_sandwich : SpectrahedronSandwich := Proof.exists_spectrahedron

theorem sdp_inapprox : SDPInapprox := by
  intro α _ _
  obtain ⟨S, h1, h2, h3, h4⟩ := Proof.sdp_inapprox (α := α)
  exact ⟨S, h1, h2, h3, fun ρ hρ K hSK hK k hk =>
    natCast_lt_of_forall_le (fun r hr => sub_le_iff_le_add.mpr (h4 ρ hρ K hSK hK r hr)) k
      (lt_sub_iff_add_lt.mpr hk)⟩
-- DOCS_END_MAIN

end Lemmata.ApproxLimitsLP

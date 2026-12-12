import LengthGrowth.ActualFlow.RotatingColumns

noncomputable section
open Set Metric Filter Topology

namespace LengthGrowth.RotatingFront.Matching
variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Coordinates at the last node. The starting offset x₀ is measured at
the nominal frequency. T includes the frequency change in its last row. -/
structure Terminal (E H G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] where
  x₀ : H
  T : E →L[ℝ] H
  Z : E →L[ℝ] ℝ
  B : H →L[ℝ] G
  P : H →L[ℝ] G
  bx : ‖x₀‖ ≤ radius
  bt : ‖T‖ ≤ 2
  bz : ‖Z‖ ≤ 1
  bb : ‖B‖ ≤ 4
  close : ‖P - B‖ ≤ 1/10^30
  residual : ‖P x₀‖ ≤ 2/10^22

/-- Correction to the stable subspace. -/
structure Graph (H : Type*) [NormedAddCommGroup H] where
  c : H → ℝ → H
  size : ∀ x z, ‖x‖ ≤ 3*radius → |z| ≤ radius → ‖c x z‖ ≤ 13/10^17
  lip : ∀ x y z w, ‖x‖ ≤ 3*radius → ‖y‖ ≤ 3*radius → |z| ≤ radius → |w| ≤ radius →
    ‖c x z - c y w‖ ≤ 1/500 * max ‖x-y‖ |z-w|

namespace Terminal
variable (d : Terminal E H G) (g : Graph H)

def offset (v : E) := d.x₀ + d.T v

theorem data {v : E} (hv : ‖v‖ ≤ radius) :
    ‖d.offset v‖ ≤ 3*radius ∧ |d.Z v| ≤ radius := by
  constructor
  · apply (norm_add_le _ _).trans
    have a := ((d.T).le_opNorm v).trans (mul_le_mul d.bt hv (norm_nonneg _) (by norm_num))
    linarith only [d.bx,a]
  · rw [← Real.norm_eq_abs]
    simpa only [one_mul] using ((d.Z).le_opNorm v).trans
      (mul_le_mul d.bz hv (norm_nonneg _) (by norm_num))

def correction (v : E) : G :=
  -d.P d.x₀ + (d.P-d.B) (d.offset v) + d.B (g.c (d.offset v) (d.Z v))

theorem size (v : E) (hv : ‖v‖ ≤ radius) :
    ‖d.correction g v‖ ≤ 1/10^15 := by
  obtain ⟨bx,bz⟩ := d.data hv
  have a := ((d.P-d.B).le_opNorm _).trans
    (mul_le_mul d.close bx (norm_nonneg _) (by norm_num))
  have b := (d.B.le_opNorm _).trans
    (mul_le_mul d.bb (g.size _ _ bx bz) (norm_nonneg _) (by norm_num))
  unfold correction
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_neg _).le.trans d.residual) a)) b).trans
  norm_num [radius]

theorem lip (u v : E) (hu : ‖u‖ ≤ radius) (hv : ‖v‖ ≤ radius) :
    ‖d.correction g u - d.correction g v‖ ≤ 1/50*‖u-v‖ := by
  have dx : ‖d.offset u-d.offset v‖ ≤ 2*‖u-v‖ := by
    unfold offset
    rw [add_sub_add_left_eq_sub,←map_sub]
    exact (d.T.le_opNorm _).trans (mul_le_mul_of_nonneg_right d.bt (norm_nonneg _))
  have dz : |d.Z u - d.Z v| ≤ 2*‖u-v‖ := by
    rw [← Real.norm_eq_abs,← map_sub]
    exact (d.Z.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (d.bz.trans (by norm_num)) (norm_nonneg _))
  obtain ⟨bx,bz⟩ := d.data hu
  obtain ⟨by',bw⟩ := d.data hv
  have dc := (g.lip _ _ _ _ bx by' bz bw).trans
    (mul_le_mul_of_nonneg_left (max_le dx dz) (by norm_num))
  have a := ((d.P-d.B).le_opNorm _).trans
    (mul_le_mul d.close dx (norm_nonneg _) (by norm_num))
  have b := (d.B.le_opNorm _).trans (mul_le_mul d.bb dc (norm_nonneg _) (by norm_num))
  unfold correction
  rw [add_sub_add_comm,add_sub_add_left_eq_sub,←map_sub,←map_sub]
  apply ((norm_add_le _ _).trans (add_le_add a b)).trans
  linarith only [norm_nonneg (u-v)]

theorem exact_offset (v : E) (h : d.P.comp d.T v = d.correction g v) :
    d.B (d.offset v - g.c (d.offset v) (d.Z v)) = 0 := by
  rw [ContinuousLinearMap.comp_apply,correction,sub_apply] at h
  rw [map_sub]
  have a : d.P (d.offset v) = d.P d.x₀ + d.P (d.T v) := map_add _ _ _
  rw [a] at h
  calc
    _ = d.P (d.T v) - (-d.P d.x₀ + (d.P d.x₀ + d.P (d.T v) - d.B (d.offset v)) +
        d.B (g.c (d.offset v) (d.Z v))) := by abel
    _ = 0 := sub_eq_zero.mpr h

end Terminal
end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.Terminal.exact_offset

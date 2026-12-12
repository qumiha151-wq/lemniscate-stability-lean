import LengthGrowth.ActualFlow.ShortFixed
import LengthGrowth.ActualFlow.ShortSquare

noncomputable section
namespace LengthGrowth.RotatingFront.Short
open Tail

variable {d : LinearData V4} (c : Sharp d) (m : Endpoint)
include c

/-- Dependence on the original two parameters. The factor 40/3
corresponds to a variation at most 4·10⁻⁷ in units of the square radius. -/
theorem graph_lip {v u : V2} (hv : ‖v‖ ≤ shot) (hu : ‖u‖ ≤ shot)
    {p q : Path V4}
    (hp : step c (m.x_bound hv) (m.z_bound hv) p = p)
    (hq : step c (m.x_bound hu) (m.z_bound hu) q = q) :
    ‖d.corr (source (m.z v) p) - d.corr (source (m.z u) q)‖ ≤
      1/100 * ‖v-u‖ := by
  have h := step_dist c (m.x_bound hv) (m.x_bound hu) (m.z_bound hv) (m.z_bound hu) p q
  rw [hp, hq] at h
  have dist_pq : dist p q ≤ 40/3 * ‖v-u‖ := by
    norm_num [tube,shot] at h
    linarith only [h,m.x_lip hv hu,m.z_lip v u,norm_nonneg (v-u)]
  have cp := source_cont (m.z v) p
  have cq := source_cont (m.z u) q
  have bp := source_bound (m.z_bound hv) p
  have bq := source_bound (m.z_bound hu) q
  rw [← d.corr_sub cp cq bp.slow bq.slow]
  apply (c.corr_bound (cp.sub cq) (source_sub (m.z_bound hv) (m.z_bound hu) p q)).trans
  norm_num [tube,shot]
  linarith only [dist_pq,m.z_lip v u,norm_nonneg (v-u)]

/-- Construction of the correction from the actual nonlinearity
and the weighted integral equation on the half-line. -/
theorem graph :
    ∃ g : Correction, ∀ v : V2, ‖v‖ ≤ shot →
      d.S (g.U v) = 0 ∧ ∃ h : ℝ → V4, h 0 = d.S (m.x v) + g.U v ∧
        ∀ t, 0 ≤ t → ‖h t‖ ≤ tube*Real.exp (-t/5) ∧
          HasDerivAt h (d.A (h t) + reaction (h t) (m.z v)) t := by
  classical
  let _ : Nonempty (Path V4) := path_nonempty
  have get (v : V2) (hv : ‖v‖ ≤ shot) :=
    solution_path c _ _ (m.x_bound hv) (m.z_bound hv)
  choose! p hp using get
  let g : Correction := {
    U := fun v => d.corr (source (m.z v) (p v))
    size := fun v hv => (properties c (hp v hv)).2.1
    lip := fun v u hv hu => graph_lip c m hv hu (hp v hv) (hp u hu) }
  exact ⟨g,fun v hv => ⟨(properties c (hp v hv)).1,(properties c (hp v hv)).2.2⟩⟩

/-- A solution of the actual infinite-time ODE starts precisely at a
finite endpoint selected by the two-dimensional shooting contraction. -/
theorem attach (b : Boundary) (ker : ∀ x, b.test x = 0 → d.S x = x) :
    ∃ v : V2, ‖v‖ ≤ shot ∧ ∃ h : ℝ → V4, h 0 = m.x v ∧
      ∀ t, 0 ≤ t → ‖h t‖ ≤ tube*Real.exp (-t/5) ∧
        HasDerivAt h (d.A (h t) + reaction (h t) (m.z v)) t := by
  obtain ⟨g,hg⟩ := graph c m
  obtain ⟨v,hv,matchv⟩ := m.match_square b g
  obtain ⟨proj,h,h0,dh⟩ := hg v hv
  have hs := ker _ matchv
  rw [map_sub,proj,sub_zero] at hs
  exact ⟨v,hv,h,by rw [h0,hs,sub_add_cancel],dh⟩

end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.graph
#print axioms LengthGrowth.RotatingFront.Short.attach

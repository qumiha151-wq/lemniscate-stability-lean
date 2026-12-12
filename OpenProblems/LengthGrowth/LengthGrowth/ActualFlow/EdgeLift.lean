import LengthGrowth.ActualFlow.RowsInverse
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge
set_option maxHeartbeats 750000

/-- The pencil before boundary conditions are imposed. -/
def raw (z : ℂ) : Jet →ₗ[ℂ] H :=
  let p (i : Fin 5) : Jet →ₗ[ℂ] H := LinearMap.proj i
  z • p 0 - (-p 4 - (5/2:ℂ) • p 2 - (2:ℂ) • p 0)

theorem lift_root {a z : ℂ} (ha : 0 < a.re) (he : a^4+5/2*a^2+2+z = 0) :
    raw z (modeJet a ha) = 0 := by
  let m := modeH a ha
  change z • ((-a)^0 • m) - (-((-a)^4 • m) - (5/2:ℂ) • ((-a)^2 • m) -
    (2:ℂ) • ((-a)^0 • m)) = 0
  simp only [smul_smul,← neg_smul,← sub_smul]
  rw [show z * (-a)^0 - (-(-a)^4 - 5/2*(-a)^2 - 2*(-a)^0) = 0 by linear_combination he]
  exact zero_smul _ _

theorem prescribe (p r : ℂ) {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re)
    (hn : b^2 ≠ c^2) :
    ∃ u v : ℂ, u*(-b) + v*(-c) = p ∧ u*(-b)^3 + v*(-c)^3 = r := by
  have nb : b ≠ 0 := by intro h; simp [h] at hb
  have nc : c ≠ 0 := by intro h; simp [h] at hc
  have nd := sub_ne_zero.mpr hn
  refine ⟨(c^2*p-r)/(b*(b^2-c^2)),(r-b^2*p)/(c*(b^2-c^2)),?_,?_⟩ <;> field_simp <;> ring

theorem compatible_sum {d e : Jet} (hd : Compatible d) (he : Compatible e) (u : ℂ) :
    Compatible (d + u • e) := by
  intro i
  filter_upwards [half_pos,hd i,he i,Lp.coeFn_add (d i.castSucc) (u • e i.castSucc),
    Lp.coeFn_smul u (e i.castSucc)] with s hs h₁ h₂ h₃ h₄
  simp only [Pi.add_apply,Pi.smul_apply,rep_add _ _ _ _ s hs.le,rep_smul u _ _ s hs.le,
    h₁,h₂,h₃,h₄,smul_eq_mul]

theorem boundary_sum (d e : Jet) (u : ℂ) (i : Fin 4) :
    boundary (d + u • e) i = boundary d i + u * boundary e i := by
  simp only [boundary,Pi.add_apply,Pi.smul_apply,rep_add _ _ _ _ 0 le_rfl,
    rep_smul u _ _ 0 le_rfl]

/-- A two-mode boundary lift. Both odd traces may be prescribed independently. -/
theorem free_odd_traces {z : ℂ} (hz : -(1/4) ≤ z.re) (f : H) (p r : ℂ) :
    ∃ d : Jet, Compatible d ∧ raw z d = f ∧ boundary d 1 = p ∧ boundary d 3 = r := by
  obtain ⟨R,⟨hr,_⟩,_⟩ := base_inverse hz
  let d := (R f).val
  have hf : raw z d = f := by
    have e : pencil (farL 0) z (R f) = f := DFunLike.congr_fun hr f
    change z • d 0 - (-d 4 - (5/2:ℂ) • d 2 - (2:ℂ) • d 0 - ((0:ℝ):ℂ) • d 1) = f at e
    rw [Complex.ofReal_zero,zero_smul,sub_zero] at e
    exact e
  obtain ⟨b,c,hb,hc,hn,eb,ec⟩ := decaying_roots hz
  obtain ⟨u,v,hp,hq⟩ := prescribe (p - boundary d 1) (r - boundary d 3) hb hc hn
  refine ⟨d + u • modeJet b hb + v • modeJet c hc,
    compatible_sum (compatible_sum (R f).property.1 (modeJet_compatible b hb) u)
      (modeJet_compatible c hc) v,?_,?_,?_⟩
  · rw [map_add,map_add,map_smul,map_smul,lift_root hb eb,lift_root hc ec,
      smul_zero,smul_zero,add_zero,add_zero,hf]
  · rw [boundary_sum,boundary_sum,modeJet_boundary,modeJet_boundary]
    change boundary d 1 + u*(-b)^1 + v*(-c)^1 = p
    rw [pow_one,pow_one,add_assoc,hp]
    abel
  · rw [boundary_sum,boundary_sum,modeJet_boundary,modeJet_boundary]
    change boundary d 3 + u*(-b)^3 + v*(-c)^3 = r
    rw [add_assoc,hq]
    abel

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.free_odd_traces

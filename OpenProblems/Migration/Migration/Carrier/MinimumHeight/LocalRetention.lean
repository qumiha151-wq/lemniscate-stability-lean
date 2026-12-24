import Migration.Carrier.LengthFrame.InitialCriteria

/-! # A local persistence estimate for occupied disks along immersed free flows -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MinimumHeight

section
open Stress RelativeGraph
variable {M : Stress.Motion} {S t s q x y a b m : ℝ}
variable {δ : ℝ} {W : Stress.Track} {z : ℂ}

variable (h : RelativeGraph.Budget W S δ)
include h

/-- The contact estimate controls either sign of the flux. The negative
sign prevents an initially occupied disk from emptying too quickly. -/
theorem reverse_rate (i : t∈Icc 0 S) : 0 ≤ W.pace t + price W δ t := by
  have k := h.balance.slice t i
  have u : (-1)*W.pace t ≤ W.Z t/4+(-1:ℝ)^2*(4*W.P t+8*(δ^4)^2*W.J t) :=
    k.pace_bound _
  have p := h.tiny.pos
  have v := mul_le_mul_of_nonneg_left (h.J_bound i) (by positivity : 0≤δ^3)
  have a := pow_le_of_le_one p.le h.tiny.unit (by decide : (3:ℕ)≠0)
  have b := pow_le_of_le_one p.le h.tiny.unit (by decide : (18:ℕ)≠0)
  have z : 0≤W.Z t := k.Z_nn
  unfold price
  linarith only [p,z,a,b,u,v,h.P_bound i]

theorem length_loss : W.J 0 ≤ W.J S + 1/2 := by
  let f := fun t => ∫ x in (0:ℝ)..t, price W δ x
  have c := h.continuous_price
  have d (t : ℝ) : HasDerivAt f (price W δ t) t :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have z : Continuous f := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have i : MonotoneOn (fun t => W.J t + f t) (Icc 0 S) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t => W.pace t + price W δ t)
      (convex_Icc ..) (h.balance.cJ.add z.continuousOn)
    · rw [interior_Icc]
      exact fun t u => ((h.balance.dJ _ u).add (d t)).hasDerivWithinAt
    rw [interior_Icc]
    exact fun _ j => reverse_rate h (Ioo_subset_Icc_self j)
  have m := i (left_mem_Icc.mpr h.balance.dur.le) (right_mem_Icc.mpr h.balance.dur.le)
    h.balance.dur.le
  change W.J 0+(∫ x in (0:ℝ)..0, price W δ x) ≤ W.J S+∫ x in (0:ℝ)..S,price W δ x at m
  rw [intervalIntegral.integral_same,add_zero] at m
  linarith only [m,h.small_price]

theorem retained (w : (W.w 0).u x = 1) : 0 < W.J S := by
  have d := h.tiny.pos
  have n : 4*δ<1 := by linarith only [d,h.tiny.small]
  have b := pow_le_pow_of_le_one d.le h.tiny.unit (by decide : 5≤18)
  have p : W.P 0 < δ^4/4 := by
    linarith only [h.bending,b,mul_lt_mul_of_pos_right n (pow_pos d 4)]
  have i : 1≤72*δ^4*W.J 0 := (h.balance.first.touch w).resolve_left (not_le.mpr p)
  have m : 72*δ^4 ≤ 1 := by
    linarith only [h.tiny.small,d,pow_le_of_le_one d.le h.tiny.unit (by decide : 4≠0)]
  have t : 0≤W.J 0 := h.balance.first.J_nn
  linarith only [i,mul_le_of_le_one_left t m,length_loss h]

end

/-! ## An occupied disk with small bending has a nearby point at the terminal time -/

section
open Stress RelativeGraph
variable {M : Stress.Motion} {S t s q x y a b m : ℝ}
variable {δ : ℝ} {W : Stress.Track} {z : ℂ}
open LengthFrame
variable {γ : ℝ → ℂ} {Z : ℝ → ℝ → ℂ}

theorem nonempty (h : Budget (M.track (M.ball (δ^4) z)) S δ)
    (p : M.γ 0 x=z) : ∃ q, δ^4*‖M.γ S q-z‖≤2 := by
  have v := retained h (x:=x) (by
    change radial (δ^4) (M.γ 0 x-z) = 1
    rw [p,sub_self,radial_zero])
  by_contra! w
  have f : (M.ball (δ^4) z S).φ = fun _ => 0 := by
    funext q
    have e := mul_le_mul_of_nonneg_right (w q).le (radial_pos (δ^4) (M.γ S q-z)).le
    have i : (M.ball (δ^4) z S).u q-1/2≤0 := by
      change radial _ _-1/2≤0
      linarith only [e,radial_distance (δ^4) (M.γ S q-z)]
    rw [Window.φ,Window.Q,max_eq_right i]
    norm_num
  change 0 < ∫ x in (0:ℝ)..M.L S,(M.ball (δ^4) z S).φ x at v
  simp [f] at v

theorem persists (h : Collar.Forward γ Z) (i : 0<S) (d : Tiny δ)
    (u : 2560000*δ*S ≤ 1) (e : localBending γ (δ^4) (γ x) ≤ δ^18)
    (l : δ^5*localLength γ (δ^4) (γ x) ≤ 1) :
    ∃ q, δ^4*‖Z S q - γ x‖≤2 := by
  have v : Budget ((chart h).track ((chart h).ball (δ^4) (γ x))) S δ := by
    refine ⟨d,u,((chart_flow h i).radial_watch (pow_pos d.pos 4) _).balance,?_,?_⟩
    · rwa [start_bending]
    rwa [start_length]
  obtain ⟨q,r⟩ := nonempty v (chart_start h x)
  have b : (chart h).γ S q ∈ Set.range (Z S) := by
    rw [←chart_image h S]
    exact ⟨q,rfl⟩
  obtain ⟨y,a⟩ := b
  exact ⟨y,by rwa [a]⟩

end

end MinimumHeight

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MinimumHeight.reverse_rate
#print axioms MigrationGeometry.Carrier.MinimumHeight.length_loss
#print axioms MigrationGeometry.Carrier.MinimumHeight.retained
#print axioms MigrationGeometry.Carrier.MinimumHeight.nonempty
#print axioms MigrationGeometry.Carrier.MinimumHeight.persists

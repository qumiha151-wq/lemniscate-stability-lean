import Migration.Carrier.Departure.BranchRegularity

/-! # Joint smoothness to all orders from a single fixed algebra norm -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section
open Modulation Modulation.Vertical

def withoutFourth (q : RealJet) : RealJet :=
  (q.1,q.2.1,q.2.2.1,q.2.2.2.1,0,q.2.2.2.2.2)

def frameData (x : ℝ) (q : RealJet) : Fields := base + normalMap x q

def completeFourth (y : ℝ × RealJet) : ℝ :=
  let p := frameData y.1 y.2
  (-(Modulation.law y.1 p))*Complex.normSq p.1 / p.1.re

theorem law_affine (x : ℝ) (z a b c w : ℂ) (r : ℝ) :
    Modulation.law x (z,a,b,c + Complex.I*r,w) =
      Modulation.law x (z,a,b,c,w) + r*z.re/Complex.normSq z := by
  simp only [Modulation.law,rest,second,add_div,Complex.add_im,Complex.sub_im]
  rw [Complex.div_im (Complex.I * _)]
  simp only [Complex.mul_im,Complex.mul_re,Complex.I_im,Complex.I_re,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem frameData_fst (x : ℝ) (q : RealJet) :
    (frameData x (withoutFourth q)).1 = (frameData x q).1 := by
  unfold frameData
  rw [normalMap_eq,normalMap_eq]
  rfl

theorem top_order (x : ℝ) (q : RealJet) :
    Modulation.law x (frameData x q) =
      Modulation.law x (frameData x (withoutFourth q)) +
        q.2.2.2.2.1 * (frameData x q).1.re / Complex.normSq (frameData x q).1 := by
  let p := frameData x (withoutFourth q)
  have h : frameData x q = (p.1,p.2.1,p.2.2.1,
      p.2.2.2.1 + Complex.I*q.2.2.2.2.1,p.2.2.2.2) := by
    unfold p frameData
    rw [normalMap_eq,normalMap_eq]
    simp [components,withoutFourth,base,frozen,pair]
  rw [h,law_affine]

end

/-! ## Smooth recovery of the top derivative wherever the tangent has positive real part -/

section

open Modulation Modulation.Vertical
variable {x : ℝ} {q : RealJet}

theorem re_pos_of_close {z : ℂ} (a : ‖z-1‖ ≤ 1/18) : 0 < z.re := by
  have u := (Complex.abs_re_le_norm (z-1)).trans a
  rw [Complex.sub_re,Complex.one_re] at u
  linarith [(abs_le.mp u).1]

theorem ne_of_re {z : ℂ} (a : 0 < z.re) : z ≠ 0 := fun e => by simp [e] at a

theorem fourth_eq (p : 0 < (frameData x q).1.re)
    (e : Modulation.law x (frameData x q) = 0) :
    q.2.2.2.2.1 = completeFourth (x,withoutFourth q) := by
  rw [top_order] at e
  have m := (Complex.normSq_pos.mpr (ne_of_re p)).ne'
  simp only [completeFourth,frameData_fst]
  field_simp at e ⊢
  linarith

theorem fourth_smooth (u : 0 < (frameData x q).1.re) :
    ContDiffAt ℝ ∞ completeFourth (x,q) := by
  let y := (x,q)
  have a : ContDiffAt ℝ ∞ (fun z : ℝ × RealJet => frameData z.1 z.2) y := by
    simp only [frameData,normalMap_eq]
    exact contDiffAt_const.add (components_smooth y).fst
  have h :=
    (law_smooth (p:=(x,frameData x q)) (ne_of_re u)).comp (f:=fun z : ℝ × RealJet => (z.1,frameData z.1 z.2)) y
      (contDiffAt_fst.prodMk a)
  have d := realC a.fst
  have b := imagC a.fst
  unfold completeFourth
  simp only [Complex.normSq_apply]
  exact (h.neg.mul ((d.mul d).add (b.mul b))).div d u.ne'

end

/-! ## Validity of the geometric equation through zero amplitude -/

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)

theorem data_zero (x : ℝ) : A.data (0,x) = 0 := by
  apply Prod.ext (A.channel_zero 0 x)
  apply Prod.ext (A.channel_zero 1 x)
  apply Prod.ext (A.channel_zero 2 x)
  apply Prod.ext (A.channel_zero 3 x)
  exact Prod.ext (A.channel_zero 4 x) (A.channel_zero 5 x)

theorem checked (p : z ∈ Strip.domain) :
    ‖(frameData z.2 (A.data z)).1 - 1‖ ≤ 1/18 ∧ check z.2 (frameData z.2 (A.data z)) = 0 := by
  rcases (sq_nonneg z.1).eq_or_lt with l|l
  · have a : z.1 = 0 := sq_eq_zero_iff.mp l.symm
    rw [show A.data z = 0 by simpa only [← a] using A.data_zero z.2,frameData,
      map_zero,add_zero,base_value]
    norm_num [base,frozen]
  let u : Amplitude := ⟨z.1^2,l,(Strip.square_bound p.1).le⟩
  have v : A.data z = branch A.D A.j A.V A.δ A.X (u,z.2) :=
    profile_entries A.D A.j A.X z.2 A.V A.δ u
  rw [v]
  exact ⟨A.law.safe (u,z.2),congrFun A.law.equation (u,z.2)⟩

theorem geometric (p : z ∈ Strip.domain) :
    0 < (frameData z.2 (A.data z)).1.re ∧
    Modulation.law z.2 (frameData z.2 (A.data z)) = 0 := by
  obtain ⟨h,e⟩ := A.checked z p
  refine ⟨re_pos_of_close h,?_⟩
  exact (Wiener.Polynomial.zero_iff one_ne_zero one_ne_zero
    (by simpa only [inv_one,mul_one] using h)).mp (Complex.ofReal_eq_zero.mp e)

theorem recovery (p : z ∈ Strip.domain) :
    A.channel 4 z = completeFourth (z.2,withoutFourth (A.data z)) ∧
    ContDiffAt ℝ ∞ completeFourth (z.2,withoutFourth (A.data z)) := by
  obtain ⟨h,e⟩ := A.geometric z p
  exact ⟨fourth_eq h e,fourth_smooth (by rw [frameData_fst]; exact h)⟩

end Branch

end

/-! ## The fourth order equation upgrades all six components together -/

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)

theorem recovery_gain {m : ℕ} (h₀ : A.Order m 0) (h₁ : A.Order m 1)
    (h₂ : A.Order m 2) (h₃ : A.Order m 3) (h₅ : A.Order m 5) : A.Order m 4 := by
  have q := Strip.opened
  have x : Strip.Layers m Strip.domain (@Prod.snd ℝ ℝ) :=
    Strip.of_smooth _ q (fun _ _ => contDiffAt_snd)
  have b : Strip.Layers m Strip.domain (fun z => (z.2,withoutFourth (A.data z))) :=
    x.pair (Strip.Layers.pair h₀ (Strip.Layers.pair h₁ (Strip.Layers.pair h₂
      (Strip.Layers.pair h₃ ((Strip.constant m q (0:ℝ)).pair h₅ q) q) q) q) q) q
  exact (b.map q completeFourth (fun z p => (A.recovery z p).2)).congr q
    (fun z p => (A.recovery z p).1)

theorem all_orders (m : ℕ) : ∀ i, A.Order m i := by
  induction m with
  | zero => exact A.channel_start
  | succ m h =>
    obtain ⟨h₀,h₁,h₂,h₃⟩ := A.lower_channels h
    have h₅ := A.time_gain h₀
    have h₄ := A.recovery_gain h₀ h₁ h₂ h₃ h₅
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    exact h₅

theorem channel_smooth (p : z ∈ Strip.domain) : ContDiffAt ℝ ∞ (A.channel i) z :=
  contDiffAt_infty.mpr fun m => (Strip.Layers.base (A.all_orders m i)).contDiffAt
    (Strip.opened.mem_nhds p)

theorem data_smooth (p : z ∈ Strip.domain) : ContDiffAt ℝ ∞ A.data z :=
  (A.channel_smooth 0 z p).prodMk ((A.channel_smooth 1 z p).prodMk
    ((A.channel_smooth 2 z p).prodMk ((A.channel_smooth 3 z p).prodMk
      ((A.channel_smooth 4 z p).prodMk (A.channel_smooth 5 z p)))))

end Branch

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.top_order
#print axioms MigrationGeometry.Carrier.Departure.fourth_eq
#print axioms MigrationGeometry.Carrier.Departure.fourth_smooth
#print axioms MigrationGeometry.Carrier.Departure.Branch.geometric
#print axioms MigrationGeometry.Carrier.Departure.Branch.recovery
#print axioms MigrationGeometry.Carrier.Departure.Branch.all_orders
#print axioms MigrationGeometry.Carrier.Departure.Branch.data_smooth

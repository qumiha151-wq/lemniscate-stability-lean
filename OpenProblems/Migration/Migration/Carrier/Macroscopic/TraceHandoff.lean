import Migration.Carrier.Macroscopic.AbsolutePlacement

/-! # From a straightening cell and the actual long history to a small macroscopic trace -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macroscopic

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

variable (h : Phase γ) (w : Forward Z)

variable {U : ℝ × ℝ → ℂ} {q : Site}

/-- Sufficient decay criterion for a periodic slope in its original cell
coordinate. The slow curve and the number of periods do not occur here. -/
structure SlopeTail (Z : ℝ → ℝ → ℂ) (U : ℝ × ℝ → ℂ) : Prop where
  regular : ∀ s ≥ 0, ∀ x, ContDiffAt ℝ ∞ U (s,x)
  cycle : ∀ s x, U (s,x+2*π) = U (s,x)
  value : ∀ t > 0, ∀ x, deriv (Z t) x - (drift:ℂ) = (t⁻¹:ℂ)*U (t⁻¹,x)

def tail (γ : ℝ → ℂ) (U : ℝ × ℝ → ℂ) (p : Site) :=
  let d := (speedScale (Comparison.axis γ p))⁻¹
  Comparison.axis γ p * ((d:ℂ)*U (d*p.1,p.2.2))

variable (v : SlopeTail Z U)
include h v

theorem tail_smooth : Smooth (tail γ U) := by
  constructor
  · intro p l
    have a := h.axis.regular p l
    have e : 0 < speedScale (Comparison.axis γ p) := speedScale_pos (h.nonzero _)
    have d := ((speedScale_smooth (ζ:=Comparison.axis γ p) (h.nonzero _)).comp p a).inv e.ne'
    have x : ContDiffAt ℝ ∞ (fun q : Site => q.2.2) p := contDiffAt_snd.snd
    have y := (v.regular _ (mul_nonneg (inv_pos.mpr e).le l) p.2.2).comp p
      (f:=fun q : Site => ((speedScale (Comparison.axis γ q))⁻¹*q.1,q.2.2))
      ((d.mul contDiffAt_fst).prodMk x)
    exact a.mul ((castC d).mul y)
  · intro p
    simp only [tail,h.axis.slow p]
    simp only [fy,Prod.fst_add,Prod.snd_add,add_zero]
  intro p
  simp only [tail,h.axis.fast p]
  simp only [fx,Prod.fst_add,Prod.snd_add,add_zero,v.cycle]

include w
theorem fast_identity (s : 0 < t) (y x : ℝ) :
    diff dx (ripple γ Z) (t,y,x) = (t⁻¹:ℂ)*tail γ U (t⁻¹,y,x) := by
  have a := localSlope_eq h w (q:=(t,y,x)) s.le
  have b : 0 < Comparison.clock γ (t,y,x) := mul_pos (speedScale_pos (h.nonzero _)) s
  rw [localSlope] at a
  rw [eq_sub_of_add_eq' a,← mul_sub,v.value _ b]
  simp only [Comparison.clock,Comparison.axis,tail,mul_inv,Complex.ofReal_mul,
    Complex.ofReal_inv]
  ring

end

/-! ## Uniform decay of the wound fast derivative before choosing the period -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

variable (h : Phase γ) (w : Forward Z)

variable {U : ℝ × ℝ → ℂ} {q : Site}

def Relaxation (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) :=
  ∀ ε > 0, ∃ t, 0 < t ∧ Fast γ Z t ε

variable (v : SlopeTail Z U)
include h w v

theorem fast_bound : ∃ C, 0 ≤ C ∧ ∀ t ≥ 1, Fast γ Z t (t⁻¹*C) := by
  obtain ⟨C,c,u⟩ := (tail_smooth h v).uniform 1 0
  refine ⟨C,c,?_⟩
  intro t b N n
  have d := zero_lt_one.trans_le b
  have k : t⁻¹ ∈ Icc (0:ℝ) 1 := ⟨by positivity,inv_le_one_of_one_le₀ b⟩
  have z := trace_cap (u (Subset.rfl : Icc (0:ℝ) 1 ⊆ Icc 0 1) n) ⟨t⁻¹,k⟩
  have g := static_smul z (t⁻¹:ℂ)
  rw [norm_inv,Complex.norm_of_nonneg d.le] at g
  have p : along (diff dx (ripple γ Z)) N t =
      (t⁻¹:ℂ) • Terminal.slice (Comparison.readAt (t₀:=0) (t₁:=1) (tail γ U) N) ⟨t⁻¹,k⟩ :=
    funext fun x => fast_identity h w v d _ x
  rwa [p]

theorem tail_relaxes : Relaxation γ Z := by
  obtain ⟨C,c,e⟩ := fast_bound h w v
  intro ε d
  let t := max (1:ℝ) (C/ε)
  have l : 1 ≤ t := le_max_left _ _
  have p := zero_lt_one.trans_le l
  have m : t⁻¹*C ≤ ε := by
    rw [inv_mul_le_iff₀ p]
    exact (div_le_iff₀ d).mp (le_max_right _ _)
  exact ⟨t,p,fun {_} n => (e t l n).enlarge m⟩

end

/-! ## Choose the microscopic duration first and the integer period last -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

variable (h : Phase γ) (w : Forward Z)

variable {P : Comparison.Sequence}
variable (l : Relaxation γ Z)
  (f : 0 ≤ F) (g : 0 ≤ G)

theorem small_target (x : 0 < ε) (c : 0 ≤ C) :
    ∃ η, 0 < η ∧ ∀ z : ℝ, |z| ≤ η → C*|z| ≤ ε := by
  obtain ⟨η,v,_,e⟩ := threshold x c
  exact ⟨η,v,fun z d => e (abs_nonneg z) d⟩

def Handoff (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (P : Comparison.Sequence) : Prop :=
  ∀ ε > 0, ∃ t η, 0 < t ∧ 0 < η ∧ ∀ᶠ N : ℤ in atTop, ∀ κ : ℝ, |κ| ≤ η →
    ∃ Y M, Y 0 = P N 0 ∧ Compared 0 t N 6 κ (shifted γ Z (remainder γ Z P) N) Y M ∧
      Trace (reduce N (Y t) - γ) ε

include h w l f g
theorem transfer (e : ExtendsFrom γ Z P 6)
    (q : ∀ᶠ N : ℤ in atTop, Admissible N 9 (remainder γ Z P N) F G) :
    Handoff γ Z P := by
  intro ε a₀
  have u := drift_pos
  have s : 0 < ε/3 := by positivity
  obtain ⟨t,b₀,d⟩ := l (ε/3/(2*drift⁻¹)) (by positivity)
  obtain ⟨C,H,η,c₀,h₀,m,k⟩ := e t b₀.le
  obtain ⟨K,k₀,j⟩ := placement_bound h w b₀.le d f g c₀
  obtain ⟨δ,r,z⟩ := small_target (C:=drift⁻¹*H) s (by positivity)
  refine ⟨t,min η δ,b₀,lt_min m r,?_⟩
  filter_upwards [q,k,small_inverse_period k₀ s,eventually_gt_atTop (0:ℤ)]
    with N b x y n κ o
  obtain ⟨Y,t₀,p⟩ := x κ (o.trans (min_le_left _ _))
  refine ⟨Y,_,t₀,p,(j n b p).enlarge ?_⟩
  rw [mul_div_cancel₀ _ (by positivity : 2*drift⁻¹ ≠ 0)]
  linarith [z κ (o.trans (min_le_right _ _))]

end

/-! ## Transfer from the selected microscopic branch to the actual macroscopic input -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

open Departure
variable {W : Background Y A 0} {D : Branch} {X₀ P U : Comparison.Sequence} {r : ℝ}
variable (v : Linked D W r 9 X₀ P U F G) (w : Forward Z)
  (b₀ : Z 0 = D.trajectory r 0) (f : 0 ≤ F)

include v w b₀ f
theorem linked_transfer (l : Relaxation (Y 0) Z) : Handoff (Y 0) Z P :=
  transfer (terminal_phase W) w l (add_nonneg f v.nonneg) v.nonneg
    (extend_linked v w b₀ (by decide)) (v.remaining w b₀)

theorem straightened_transfer {T : ℝ × ℝ → ℂ} (p : SlopeTail Z T) :
    Handoff (Y 0) Z P :=
  linked_transfer v w b₀ f (tail_relaxes (terminal_phase W) w p)

end

end Macroscopic

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macroscopic.tail_smooth
#print axioms MigrationGeometry.Carrier.Macroscopic.fast_identity
#print axioms MigrationGeometry.Carrier.Macroscopic.fast_bound
#print axioms MigrationGeometry.Carrier.Macroscopic.tail_relaxes
#print axioms MigrationGeometry.Carrier.Macroscopic.transfer
#print axioms MigrationGeometry.Carrier.Macroscopic.straightened_transfer

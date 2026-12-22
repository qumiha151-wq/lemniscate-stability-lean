import Migration.Carrier.TraceSpace.HomogeneousLift

/-! # Putting the initial discrepancy into the background with a controlled residual -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

open Damped Reconstruction Comparison
variable {p : ℤ → Paths a b}

variable {r ξ : ℝ} {l : a ≤ b}

theorem cooling_size (l : a ≤ b) (o : 1 ≤ L) (r : 0 < R)
    (s : OrderSum (LongPeriod.weight N) 5 p) (u : uniform N p ≤ A)
    (h : orderNorm (LongPeriod.weight N) 5 p ≤ R*(gain L 0*A)) :
    Size N L R (view N (cooling l N L p)) A A := by
  have t := (order_lower (weight_one N) (by decide : 1 ≤ 5) s).1
  have g (i) (k : i ≤ 4) := (cooling_cap l s L k).1
  have w := zero_lt_one.trans_le o
  have d := (norm_nn (long_weight N).nn _ _).trans u
  constructor
  · have y := coefficient_bound (q:=cooling l N L p) (M:=1) t
      (fun m => by rw [one_mul]; exact initial_cap l (by unfold price; positivity) _)
    refine ⟨_,y.1,rfl,y.2.trans ?_⟩
    rw [one_mul]; exact u
  intro i k
  rw [closed_jet g k]
  refine ⟨⟨_,g i k,rfl,(cooling_cap l s L k).2.trans (h.trans ?_)⟩,
    _,g i k,rfl,(cooling_integral l w t k).trans ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (gain_mono o (Nat.zero_le _)) d) r.le
  exact mul_le_mul_of_nonneg_left u (gain_nn w _)

structure Seed (l : a ≤ b) (N : ℤ) (L R : ℝ) (φ : ℝ → ℂ) (u : Wiener.Field a b) (A : ℝ) : Prop where
  size : Size N L R u A A
  regular : Classical 4 u
  equation : Time l u (-weighted L u-jet 4 u)
  initial : ∀ x, u (⟨a,left_mem_Icc.mpr l⟩,x) = φ x

theorem seed_exists (l : a ≤ b) (o : 1 ≤ L) (n : 0 < N) {φ : ℝ → ℂ}
    (u : Static N 1 φ A) (p : Static N 5 φ B) (a₀ : 0 < A) :
    ∃ R, 1 ≤ R ∧ ∃ f, Seed l N L R φ f A := by
  obtain ⟨q,s,e,c⟩ := p.cap (a:=a) (b:=b)
  have d := u.cap (a:=a) (b:=b)
  rw [← e] at d
  have h : 0 < gain L 0*A := by unfold gain; positivity
  let R := max 1 (B/(gain L 0*A))
  have r : 1 ≤ R := le_max_left _ _
  have b₀ : B ≤ R*(gain L 0*A) := (div_le_iff₀ h).mp (le_max_right _ _)
  refine ⟨R,r,view N (cooling l N L q),
    cooling_size l o (zero_lt_one.trans_le r) s (d.read n s) (c.trans b₀),
    cooling_classical l s L,cooling_equation l s L,?_⟩
  intro x
  rw [cooling_trace,e]

end

/-! ## The price of the homogeneous lift in the nonlinear problem -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j k : ℕ}
variable {f g u v W x y z : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {φ : ℝ → ℂ} {μ S C : ℝ} {V α : Wiener.Field a b}
  {Z : BaseJet a b} {T : Action a b}

theorem close_zero (N : ℤ) (L R : ℝ) (h : 0 ≤ δ) :
    Close N L R (0 : Wiener.Field a b) δ := by
  intro i _
  have t : jet (i+1) (0 : Wiener.Field a b) = 0 := by
    funext y
    change iteratedDeriv (i+1) (0 : ℝ → ℂ) y.2 = 0
    simp
  rw [t]
  exact (Graded.zero ..).enlarge h

theorem Size.close (h : Size N L R f A M) (n : 0 < N) (s : 1 ≤ L) (r : 0 < R) :
    Close N L R f (A+64*M) := fun _ t => h.graded n s r t

theorem Close.enlarge (h : Close N L R u A) (t : A ≤ B) : Close N L R u B :=
  fun _ i => (h _ i).enlarge t

theorem Close.add (p : Close N L R u A) (q : Close N L R v B)
    (x : Classical 4 u) (y : Classical 4 v) : Close N L R (u+v) (A+B) := by
  intro i k
  rw [jet_add x y (by omega)]
  exact (p i k).add (q i k)

theorem Close.against_zero (p : Close N L R u A) : Apart N L R 1 u 0 A := by
  intro i k
  have t : jet (i+1) (0 : Wiener.Field a b) = 0 := by
    funext y
    change iteratedDeriv (i+1) (0 : ℝ → ℂ) y.2 = 0
    simp
  rw [one_mul,t,sub_zero]
  exact p i k

theorem Seed.close (p : Seed l N L R φ u A) (n : 0 < N) (s : 1 ≤ L) (r : 0 < R) :
    Close N L R u (65*A) :=
  (p.size.close n s r).enlarge (le_of_eq (by ring))

theorem Seed.linear (p : Seed l N L R φ u A) (s : 0 < L) :
    Joint N 1 R (-weighted L u-jet 4 u) (A+A) := by
  have e := p.size.jets 0 (by decide)
  rw [zero_jet] at e
  have z := (e.smul ((L^4:ℝ):ℂ)).neg.sub (p.size.jets 4 le_rfl)
  rw [gain_top,one_mul,Complex.norm_of_nonneg (by positivity),gain,Nat.sub_zero,
    mul_inv_cancel_left₀ (by positivity)] at z
  exact z

end

/-! ## Bounding the initial nonlinear residual using only the low norm -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j : ℕ}
variable {f g u v W : Wiener.Field a b}

open Evolution Frequency LongPeriod
variable {l : a ≤ b} {φ : ℝ → ℂ} {μ S C : ℝ} {V α : Wiener.Field a b}
  {Z : BaseJet a b} {T : Action a b}

variable (p : Seed l N L R φ u A) (n : 0 < N) (h : Range L R δ) (z : Bounded N 4 Z K)
  (s : 16*(δ*K) ≤ 1/2) (c : ChangeBound K C) (k : 65*A ≤ δ)

theorem coefficient_cap (d : Bounded N 4 Z K) : Cap N 1 (coeff Z) (K^4) := by
  have e : coeff Z = (Z.z⁻¹ * star (Z.z⁻¹))^2 := by
    funext y
    rw [coeff,speed_formula]
    rfl
  rw [e,show K^4=(K*K)^2 by ring]
  exact lower_cap ((d.inv.mul d.inv.cap_star).cap_pow 2) (by decide)

def shiftedVelocity (L : ℝ) (V u : Wiener.Field a b) := V+(-weighted L u-jet 4 u)
def overhead (K C : ℝ) := 3+K^4+C*65

include p n h z s c k
theorem seed_residual (v₀ : Joint N 1 R (original V Z) A) (c₀ : 0 ≤ C) :
    Joint N 1 R (original (shiftedVelocity L V u) (update Z u)) (overhead K C * A) := by
  have m := p.close n h.one h.ratio
  have y := c h z s (star_one _) (m.enlarge k) (close_zero _ _ _ h.nonnegative)
    m.against_zero
  rw [one_mul,update_zero] at y
  have g := (p.size.jets 4 le_rfl).mul_left (coefficient_cap z)
  rw [gain_top,one_mul] at g
  have e : original (shiftedVelocity L V u) (update Z u) =
      original V Z + (-weighted L u-jet 4 u) + coeff Z * jet 4 u +
      (remainderTerm (coeff Z) (update Z u) - remainderTerm (coeff Z) Z) := by
    rw [original_eq _ (coeff Z),original_eq V (coeff Z)]
    simp only [shiftedVelocity,update]
    ring
  rw [e]
  refine (((v₀.add (p.linear h.pos)).add g).add y).enlarge h.ratio.le ?_
  have t : L⁻¹+δ ≤ 1 := by simpa [saving] using h.upper 3
  have a₀ := v₀.nn
  unfold overhead
  linarith [mul_le_mul_of_nonneg_right t (mul_nonneg c₀ a₀)]

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.seed_exists
#print axioms MigrationGeometry.Carrier.TraceSpace.Seed.linear
#print axioms MigrationGeometry.Carrier.TraceSpace.Seed.close
#print axioms MigrationGeometry.Carrier.TraceSpace.seed_residual

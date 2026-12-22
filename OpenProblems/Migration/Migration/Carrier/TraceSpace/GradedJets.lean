import Migration.Carrier.TraceSpace.GradedReciprocal

/-! # A common charge for all differentiated solution fields -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

open Damped Reconstruction Comparison
variable {p : ℤ → Paths a b}

theorem scalar_step (N : ℤ) (p : ℤ → Paths a b) (i : ℕ) :
    scalarTerm N 1 (scalarTerm N i p) = scalarTerm N (i+1) p := by
  funext m
  simp only [scalarTerm,pow_zero,mul_one,smul_smul,pow_succ']

theorem full_symbols (n : 0 < N) (h : ∀ i ≤ k, ∃ M, Cap N 1 (jet i f) M)
    (t : i ≤ k) :
    OrderSum (LongPeriod.weight N) 1 (scalarTerm N i (coefficients N f)) ∧
    view N (scalarTerm N i (coefficients N f)) = jet i f := by
  induction i with
  | zero =>
    obtain ⟨A,v⟩ := h 0 t
    rw [zero_jet] at v
    rw [zero_jet,Damped.scalar_zero]
    exact ⟨(summed n v).1,represent n v⟩
  | succ i ih =>
    obtain ⟨s,v⟩ := ih (by omega)
    have u := (Terminal.lower_symbol (j:=0) s).1
    rw [scalar_step] at u
    have z : view N (scalarTerm N (i+1) (coefficients N f)) = jet (i+1) f := by
      funext y
      let l := y.1.property.1.trans y.1.property.2
      symm
      change Terminal.slice (jet (i+1) f) y.1 y.2 = _
      rw [step_jet,← v,Terminal.slice_eq]
      exact (signal_space l y.2 s u y.1).deriv.trans (signal_eq l _ _ _ _)
    obtain ⟨_,q,d,e,_⟩ := h (i+1) t
    have w := Wiener.unique n u d (z.trans e.symm)
    exact ⟨w.symm ▸ d,z⟩

structure Size (N : ℤ) (L R : ℝ) (f : Wiener.Field a b) (A M : ℝ) : Prop where
  trace : Cap N 1 f A
  jets : ∀ i ≤ 4, Joint N 1 R (jet i f) (gain L i * M)

theorem Size.symbols (h : Size N L R f A M) (n : 0 < N) (t : i ≤ 4) :
    OrderSum (LongPeriod.weight N) 1 (scalarTerm N i (coefficients N f)) ∧
    view N (scalarTerm N i (coefficients N f)) = jet i f :=
  full_symbols n (fun j k => ⟨_,(h.jets j k).cap⟩) t

end

/-! ## One scale works for all first through fourth derivatives -/

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

open Damped Reconstruction Comparison
variable {p : ℤ → Paths a b}

def radius (L ξ : ℝ) := 2*max L |ξ|
def account (L R ξ : ℝ) (x : Paths a b) :=
  ‖x‖ + 16 * ((L^4+|ξ|^4)*‖incl a b x‖ + R⁻¹*((L^4+|ξ|^4)*‖x‖))

theorem radius_price (l : 1 ≤ L) (ξ : ℝ) : radius L ξ ^4 ≤ 16*(L^4+|ξ|^4) := by
  rw [radius,mul_pow,show (2:ℝ)^4 = 16 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total L |ξ| with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (by positivity)

theorem account_packet (l : 1 ≤ L) (r : 0 < R) (ξ : ℝ) (x : Paths a b) :
    Packet R (radius L ξ) x (account L R ξ x) := by
  have c : 0 ≤ (L^4+|ξ|^4)*‖incl a b x‖ := by positivity
  have d : 0 ≤ R⁻¹*((L^4+|ξ|^4)*‖x‖) := by positivity
  unfold account
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith [norm_nonneg x,mul_le_mul_of_nonneg_right (radius_price l ξ)
      (norm_nonneg (incl a b x))]
  rw [← inv_mul_le_iff₀ r]
  linarith [norm_nonneg x,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (radius_price l ξ) (norm_nonneg x))
    (inv_nonneg.mpr r.le)]

theorem jet_atom (l : 1 ≤ L) (r : 0 < R) (N m : ℤ) (p : ℤ → Paths a b) (i : ℕ) :
    Atom N L R i m (radius L (waveNo N m)) (scalarTerm N (i+1) p m)
      (LongPeriod.weight N m * account L R (waveNo N m) (p m)) := by
  let ξ := waveNo N m
  have s := account_packet l r ξ (p m)
  have d := s.nn
  have h₀ := le_max_left L |ξ|
  have h₁ := le_max_right L |ξ|
  have k : |ξ| ≤ radius L ξ := by unfold radius; linarith
  refine ⟨by change L ≤ radius L ξ; unfold radius; linarith,?_,
    mul_nonneg ((long_weight N).nn m) d,?_⟩
  · change 1 + |ξ| ≤ radius L ξ
    unfold radius
    linarith
  apply (s.smul (TwoModes.symbolN N m^(i+1))).grow r.le
  rw [norm_pow,TwoModes.symbolN,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (abs_nonneg ξ) k _)
    (le_add_of_nonneg_left zero_le_one) (abs_nonneg ξ)
    (pow_nonneg ((abs_nonneg ξ).trans k) _)) d

end

/-! ## Summing the common charges in terms of the two fourth-order estimates -/

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

open Damped Reconstruction Comparison
variable {p : ℤ → Paths a b}

def total (N : ℤ) (L R : ℝ) (p : ℤ → Paths a b) :=
  fun m => LongPeriod.weight N m * account L R (waveNo N m) (p m)

def uniform (N : ℤ) (p : ℤ → Paths a b) := orderNorm (LongPeriod.weight N) 1 p
def integralCost (N : ℤ) (p : ℤ → Paths a b) :=
  orderNorm (LongPeriod.weight N) 1 (incl a b ∘ p)

theorem total_sum (s : OrderSum (LongPeriod.weight N) 1 p)
    (u : OrderSum (LongPeriod.weight N) 1 (scalarTerm N 4 p)) (L R : ℝ) :
    HasSum (total N L R p)
      (uniform N p + 16*((L^4 * integralCost N p + integralCost N (scalarTerm N 4 p)) +
        R⁻¹*(L^4 * uniform N p + uniform N (scalarTerm N 4 p)))) := by
  have t := (((mass_sum s).hasSum.mul_left (L^4)).add (mass_sum u).hasSum)
  have z := ((s.hasSum.mul_left (L^4)).add u.hasSum).mul_left R⁻¹
  apply (s.hasSum.add ((t.add z).mul_left 16)).congr_fun
  intro m
  simp only [total,account,Function.comp_apply,scalarTerm,map_smul,norm_smul,norm_pow,
    TwoModes.symbolN,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,pow_one]
  ring

theorem total_bound (l : 0 < L) (r : 0 < R)
    (s : OrderSum (LongPeriod.weight N) 1 p)
    (u : OrderSum (LongPeriod.weight N) 1 (scalarTerm N 4 p))
    (c : uniform N p ≤ A)
    (c₀ : uniform N p ≤ R * (gain L 0 * M)) (c₄ : uniform N (scalarTerm N 4 p) ≤ R*M)
    (d₀ : integralCost N p ≤ gain L 0 * M) (d₄ : integralCost N (scalarTerm N 4 p) ≤ M) :
    Summable (total N L R p) ∧ ∑' m, total N L R p m ≤ A+64*M := by
  have h := total_sum s u L R
  refine ⟨h.summable,h.tsum_eq.trans_le ?_⟩
  have y : L^4 * (gain L 0 * M) = M := by
    unfold gain
    rw [Nat.sub_zero,mul_inv_cancel_left₀ (by positivity)]
  have g := mul_le_mul_of_nonneg_left d₀ (pow_nonneg l.le 4)
  rw [y] at g
  have w := mul_le_mul_of_nonneg_left c₀ (pow_nonneg l.le 4)
  rw [mul_left_comm _ R,y] at w
  have e := add_le_add w c₄
  rw [← mul_add] at e
  linarith [(inv_mul_le_iff₀ r).mpr e]

end

/-! ## All derivatives of the correction from the same low trace -/

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

open Damped Reconstruction Comparison
variable {p : ℤ → Paths a b}

namespace Size
variable (s : Size N L R f A M) (n : 0 < N) (l : 1 ≤ L) (r : 0 < R)

include s n l r
theorem graded (k : i ≤ 3) : Graded N L R i (jet (i+1) f) (A+64*M) := by
  let p := coefficients N f
  obtain ⟨h,c⟩ := summed n s.trace
  obtain ⟨u,v⟩ := s.symbols n (i:=4) le_rfl
  have d₀ := s.jets 0 (by decide)
  have d₄ := s.jets 4 le_rfl
  rw [zero_jet,← represent n s.trace] at d₀
  rw [← v,gain_top,one_mul] at d₄
  obtain ⟨y,z⟩ := total_bound (zero_lt_one.trans_le l) r h u c
    (d₀.cap.read n h) (d₄.cap.read n u) (d₀.mass.read n h) (d₄.mass.read n u)
  refine ⟨ℤ,id,fun m => radius L (waveNo N m),scalarTerm N (i+1) p,total N L R p,
    fun m => jet_atom l r N m p i,y,z,?_⟩
  intro x
  obtain ⟨m,t⟩ := s.symbols n (i:=i+1) (by omega)
  rw [← t]
  exact value_sum x.1 x.2 m

omit n l r in
theorem nonnegative : 0 ≤ M := by
  have h := (s.jets 4 le_rfl).nn
  rwa [gain_top,one_mul] at h
end Size

variable {μ : ℝ} {c : Wiener.Field a b} {T : Action a b} {l : a ≤ b}

theorem StrongSolve.size (h : StrongSolve l N 1 L μ c T B H) (p : Joint N 1 R f M) :
    Size N L R (T f) (H*M) (B*M) := by
  have t := h.timeControl.bound p.mass
  refine ⟨t.2,fun i k => ⟨?_,t.1 i k⟩⟩
  exact (h.bound p.cap i k).enlarge (le_of_eq (by ring))

theorem StrongSolve.change (h : StrongSolve l N 1 L μ c T B H) (p : Joint N 1 R f M)
    (q : Joint N 1 R g A) (t : Joint N 1 R (f-g) D) :
    Size N L R (T f-T g) (H*D) (B*D) := by
  have z := h.timeControl.difference p.cap q.cap t.mass
  refine ⟨z.2,fun i k => ⟨?_,z.1 i k⟩⟩
  exact (h.difference p.cap q.cap t.cap i k).enlarge (le_of_eq (by ring))

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.Size.symbols
#print axioms MigrationGeometry.Carrier.TraceSpace.jet_atom
#print axioms MigrationGeometry.Carrier.TraceSpace.total_bound
#print axioms MigrationGeometry.Carrier.TraceSpace.Size.graded
#print axioms MigrationGeometry.Carrier.TraceSpace.StrongSolve.change

import Migration.Carrier.CellFourier.ColumnPairing

/-! # Pointwise recovery of all terms of the moving normal differential -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CellFourier

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open PhaseLinear Macro TwoModes
variable {A B σ : ℝ} (d : Dilation A B a b σ) {y z : Slot → Paths a b}

open Assembly MovingFrame
variable {H : Tangent} {η C : ℝ}
  (g₀ : Dilation A B a b (TwoModes.rate N))

variable {Y : ℝ → ℝ → ℂ} {L : ℝ} {R : Modulation.Remainders} {M : Column → ℝ}
  (P : Matrix R N a b j M)

def jetH (N : ℤ) (y z : Slot → Paths a b) (τ : Icc a b) (x : ℝ) : Modulation.Horizontal.High :=
  (planeJet N 3 y τ x,planeJet N 4 y τ x,planeJet N 5 y τ x,planeJet N 6 y τ x,
    planeJet N 1 z τ x,planeJet N 2 z τ x)

theorem coord_cart (v : Vec) (i : Bool) : coord (cart v) i = (v i).re := by
  cases i <;> simp [coord,cart]

theorem plane_component (N : ℤ) (r : ℕ) (y : Slot → Paths a b) (i : Bool) :
    (value N (planeTerm N r i y) τ x).re = coord (planeJet N r y τ x) i := by
  rw [planeJet,coord_cart]
  rfl

theorem value_step (p : ℤ → Paths a b) (N : ℤ) :
    (value N ((N:ℂ)⁻¹ • p) τ x).re = (N:ℝ)⁻¹ * (value N p τ x).re := by
  rw [value_smul,← Complex.ofReal_intCast,← Complex.ofReal_inv,Complex.re_ofReal_mul]

theorem entry_real (N : ℤ) (y z : Slot → Paths a b) (p q : ℤ → Paths a b) (i : Column) :
    (value N (entry N y z p q i) τ x).re =
      inputAt (N:ℝ)⁻¹ (planeJet N 1 y τ x) (planeJet N 2 y τ x) (planeJet N 0 z τ x)
        (jetH N y z τ x) (jetV N p q τ x) i := by
  rcases i with (⟨r,i⟩ | ⟨r,i⟩ | r) <;> fin_cases r <;>
    simp [entry,inputAt,smallPlane,higherPlane,microTerm,jetH,jetV,select,realJet,value_step,
      plane_component,sq,mul_assoc]

end

/-! ## Pointwise identification of the entire lower-order operator -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open PhaseLinear Macro TwoModes
variable {A B σ : ℝ} (d : Dilation A B a b σ) {y z : Slot → Paths a b}

open Assembly MovingFrame
variable {H : Tangent} {η C : ℝ}
  (g₀ : Dilation A B a b (TwoModes.rate N))

variable {Y : ℝ → ℝ → ℂ} {L : ℝ} {R : Modulation.Remainders} {M : Column → ℝ}
  (P : Matrix R N a b j M)

variable (n : 0 < N) (r : 0 < η) (l : η ≤ 1/2)
  (t : Planar N (supScale a b) j η y z C) (s : Vertical N (supScale a b) j p q L)

include n r l t s

theorem correction_real :
    (value N (correction (supTimes a b) N P.W y z p q) τ x).re =
      remainder R (point N τ x) (planeJet N 1 y τ x) (planeJet N 2 y τ x)
        (planeJet N 0 z τ x) (jetH N y z τ x) (jetV N p q τ x) := by
  have b (i) : OrderSum (weight N) j (entry N y z p q i) := (entry_bound n t s r l i).1
  have m := correction_value n r l P.expands t s (fun i => represents_field (b i))
  rw [m.eval τ x,Complex.re_sum,← sum_pairing]
  apply Finset.sum_congr rfl
  intro i _
  change (column R i (point N τ x) * field N (entry N y z p q i) τ x).re = _
  rw [Complex.mul_re,column_real,zero_mul,sub_zero,field_eq,entry_real]
  rfl

end

/-! ## The real part of the full coefficient law is the differential on the reconstructed jets -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open PhaseLinear Macro TwoModes
variable {A B σ : ℝ} (d : Dilation A B a b σ) {y z : Slot → Paths a b}

open Assembly MovingFrame
variable {H : Tangent} {η C : ℝ}
  (g₀ : Dilation A B a b (TwoModes.rate N))

variable {Y : ℝ → ℝ → ℂ} {L : ℝ} {R : Modulation.Remainders} {M : Column → ℝ}
  (P : Matrix R N a b j M)

variable (n : 0 < N) (r : 0 < η) (l : η ≤ 1/2)
  (t : Planar N (supScale a b) j η y z C) (s : Vertical N (supScale a b) j p q L)

variable {d₀ : ℝ} (c : Rate H.c A B d₀)

def variation (R : Modulation.Remainders) (Y : ℝ → ℝ → ℂ)
    (w : Modulation.CellPoint) (a b z : ℂ) (u : Modulation.Horizontal.High)
    (v : Modulation.Vertical.RealJet) :=
  Modulation.Horizontal.principal Y w a b z +
    (v.2.2.2.2.2 + Modulation.speedPower Y w * jacReal w.2.1 v) + remainder R w a b z u v

def realLaw (R : Modulation.Remainders) (Y : ℝ → ℝ → ℂ) (N : ℤ)
    (y z : Slot → Paths a b) (p q : ℤ → Paths a b) (τ : Icc a b) (x : ℝ) :=
  variation R Y (point N τ x) (planeJet N 1 y τ x) (planeJet N 2 y τ x)
    (planeJet N 0 z τ x) (jetH N y z τ x) (jetV N p q τ x)

include n t s

theorem principal_sum :
    OrderSum (weight N) j (horizontal g₀ (supTimes a b) H y z) ∧
    OrderSum (weight N) j (lhs c g₀.clock (supTimes a b) N p q) := by
  obtain ⟨_,_,u⟩ := spatial_rows (supTimes a b) g₀ n H t
  have m := (TwoModes.product_sum g₀ (supTimes a b) n H.divide.mat u).2
  have v := (physical_bound n s.space).2.1
  exact ⟨(normal_out n m).1,(Center.order_add (long_weight N) s.time
    (LongPeriod.times_bound c g₀.clock (supTimes a b) n v).2.1).1⟩

include r l

theorem real_law (h : H.Fits Y A B) :
    (value N (law g₀ c (supTimes a b) P y z p q) τ x).re =
      realLaw R Y N y z p q τ x := by
  obtain ⟨b₁,b₂⟩ := principal_sum g₀ n t s c
  have b₃ := (lower_estimate (supTimes a b) n r l P.expands t s).1
  change (value N (horizontal g₀ (supTimes a b) H y z +
      lhs c g₀.clock (supTimes a b) N p q + correction (supTimes a b) N P.W y z p q) τ x).re = _
  rw [value_add τ x (Center.order_add (long_weight N) b₁ b₂).1 b₃,value_add τ x b₁ b₂,
    Complex.add_re,Complex.add_re,horizontal_real τ x g₀ n h t,vertical_real τ x g₀ c n h s,
    correction_real τ x P n r l t s]
  rfl

end

/-! ## Pointwise right inversion with the exact same jets as the physical differential -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j k : ℕ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℂ} (τ : Icc a b) (x : ℝ)

open PhaseLinear Macro TwoModes
variable {A B σ : ℝ} (d : Dilation A B a b σ) {y z : Slot → Paths a b}

open Assembly MovingFrame
variable {H : Tangent} {η C : ℝ}
  (g₀ : Dilation A B a b (TwoModes.rate N))

variable {Y : ℝ → ℝ → ℂ} {L : ℝ} {R : Modulation.Remainders} {M : Column → ℝ}
  (P : Matrix R N a b j M)

variable (n : 0 < N) (r : 0 < η) (l : η ≤ 1/2)
  (t : Planar N (supScale a b) j η y z C) (s : Vertical N (supScale a b) j p q L)

variable {d₀ : ℝ} (c : Rate H.c A B d₀)

variable {J : ℝ} {u : ℤ → Paths a b}

theorem variation_formula (R : Modulation.Remainders) (Y U : ℝ → ℝ → ℂ) (V : ℝ → Jet)
    (w e τ x : ℝ) :
    variation R Y (e,x,Modulation.slowTime e τ,e*x)
      (Modulation.da U τ x) (Modulation.da (Modulation.da U) τ x) (Modulation.dt U τ x)
      (Modulation.Horizontal.extra U τ x) (Modulation.Vertical.entries (V τ) x w) =
    R.value Y U V w e τ x := by
  simp only [variation,remainder,Modulation.Remainders.value,Modulation.Vertical.entries,
    jacReal,Jet.J]
  ring

include n r l in
theorem Answer.pointwise (D : Answer g₀ c R j M η C L J) (h : H.Fits Y A B)
    (v : OrderSum (weight N) j u) :
    realLaw R Y N (D.sup.y u) (D.sup.z u) (D.sup.U u) (D.sup.u u) τ x =
      (value N u τ x).re := by
  obtain ⟨p,q,w⟩ := D.proof.sup v
  rw [← real_law τ x g₀ D.matrix n r l p q c h]
  exact congrArg (fun a => (value N a τ x).re) w

end

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.entry_real
#print axioms MigrationGeometry.Carrier.CellFourier.correction_real
#print axioms MigrationGeometry.Carrier.CellFourier.real_law
#print axioms MigrationGeometry.Carrier.CellFourier.variation_formula
#print axioms MigrationGeometry.Carrier.CellFourier.Answer.pointwise

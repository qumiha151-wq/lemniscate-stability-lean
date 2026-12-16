import SolitonClassification.MomentCone

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- Six traces in the arclength frame. The last two are the signed
curvature and its first arclength derivative. -/
inductive Slot where
  | x | y | tx | ty | k | v
  deriving DecidableEq, Fintype

/-- Period, dilation rate, angular rate, and constant velocity. -/
inductive Label where
  | len | dil | rot | dx | dy
  deriving DecidableEq, Fintype

abbrev Key := Label ⊕ (ℚ × Slot)
abbrev Row := Poly Key

def parameters {E : Type*} (x : Key → E) (i : Label) := x (.inl i)
def atTime {E : Type*} (x : Key → E) (s : ℚ) (i : Slot) := x (.inr (s,i))

def samples {E : Type*} (b : Label → E) (z : ℝ → Slot → E) : Key → E
  | .inl i => b i
  | .inr (t,i) => z t i

def last {A : Type*} [CommRing A] (half : A) (b : Label → A) (z : Slot → A) :=
  -b .dil * (-z .x*z .ty + z .y*z .tx) -
   b .rot * (z .x*z .tx + z .y*z .ty) +
   b .dx*z .ty - b .dy*z .tx - half*z .k ^ 3

def field {A : Type*} [CommRing A] (half : A) (b : Label → A) (z : Slot → A) : Slot → A
  | .x => z .tx
  | .y => z .ty
  | .tx => -z .k * z .ty
  | .ty => z .k * z .tx
  | .k => z .v
  | .v => last half b z

/-- Rate in time scaled to one period. -/
def rhs (b : Label → ℝ) (z : Slot → ℝ) (i : Slot) : ℝ :=
  field (1/2 : ℝ) b z i * b .len

def coeff (i : Label) : Row := X (.inl i)
def entry (t : ℚ) (i : Slot) : Row := X (.inr (t,i))
def rhsRow (t : ℚ) (i : Slot) : Row := field (C (1/2 : ℚ)) coeff (entry t) i * coeff .len

@[simp] theorem val_coeff (x : Key → ℝ) (i : Label) :
    value x (coeff i) = parameters x i := value_X x _
@[simp] theorem val_entry (x : Key → ℝ) (t : ℚ) (i : Slot) :
    value x (entry t i) = atTime x t i := value_X x _

@[simp] theorem val_neg {ι : Type*} (x : ι → ℝ) (p : Poly ι) :
    value x (-p) = -value x p := map_neg _ _
@[simp] theorem val_pow {ι : Type*} (x : ι → ℝ) (p : Poly ι) (n : ℕ) :
    value x (p^n) = (value x p)^n := by simp [value]

@[simp] theorem val_rhsRow (x : Key → ℝ) (t : ℚ) (i : Slot) :
    value x (rhsRow t i) = rhs (parameters x) (atTime x t) i := by
  cases i <;> simp [rhsRow,rhs,field,last]

structure Loop (b : Label → ℝ) (z : ℝ → Slot → ℝ) : Prop where
  pos : 0 < b .len
  period : Function.Periodic z 1
  unit : ∀ t, z t .tx ^ 2 + z t .ty ^ 2 = 1
  law : ∀ i t, HasDerivAt (fun s => z s i) (rhs b (z t) i) t

theorem rhs_cont {z : ℝ → Slot → ℝ} (c : ∀ i, Continuous (fun t => z t i))
    (b : Label → ℝ) (i : Slot) : Continuous (fun t => rhs b (z t) i) := by
  cases i <;> simp only [rhs,field,last] <;> fun_prop

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.val_rhsRow
#print axioms ClosedSimilarity.ShapeMoments.rhs_cont

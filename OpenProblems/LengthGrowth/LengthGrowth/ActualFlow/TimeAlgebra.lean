import LengthGrowth.ActualFlow.TimeBase
import LengthGrowth.ActualFlow.ArcParam

/-! Closure of positive-time regularity under scalar algebra, spatial
integration, and evaluation at a fixed spatial point. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 700000

variable {n : ℕ} {f g : ℝ → ℝ → ℝ}

theorem TimeReg.static (n : ℕ) {v : ℝ → ℝ} (hv : Continuous v) :
    TimeReg n (fun _ z => v z) := by
  induction n generalizing v with
  | zero => exact TimeReg.of_base (fun _ _ _ _ => (hv.comp continuous_snd).continuousOn)
  | succ n ih =>
    refine TimeReg.of_step (fun _ _ _ _ => (hv.comp continuous_snd).continuousOn) ?_
      (ih (v := fun _ => 0) continuous_const)
    exact fun t _ z _ => hasDerivAt_const t (v z)

theorem TimeReg.const (n : ℕ) (c : ℝ) : TimeReg n (fun _ _ => c) :=
  TimeReg.static n continuous_const

theorem TimeReg.add (h : TimeReg n f) (k : TimeReg n g) :
    TimeReg n (fun t z => f t z + g t z) := by
  induction n generalizing f g with
  | zero => exact TimeReg.of_base (fun _ _ ha hT => (h.base ha hT).add (k.base ha hT))
  | succ n ih =>
    obtain ⟨u,du,hu⟩ := h.step
    obtain ⟨v,dv,hv⟩ := k.step
    exact TimeReg.of_step (fun _ _ ha hT => (h.base ha hT).add (k.base ha hT))
      (fun t ht z hz => (du t ht z hz).add (dv t ht z hz)) (ih hu hv)

theorem TimeReg.sub (h : TimeReg n f) (k : TimeReg n g) :
    TimeReg n (fun t z => f t z - g t z) := by
  induction n generalizing f g with
  | zero => exact TimeReg.of_base (fun _ _ ha hT => (h.base ha hT).sub (k.base ha hT))
  | succ n ih =>
    obtain ⟨u,du,hu⟩ := h.step
    obtain ⟨v,dv,hv⟩ := k.step
    exact TimeReg.of_step (fun _ _ ha hT => (h.base ha hT).sub (k.base ha hT))
      (fun t ht z hz => (du t ht z hz).sub (dv t ht z hz)) (ih hu hv)

theorem TimeReg.mul (h : TimeReg n f) (k : TimeReg n g) :
    TimeReg n (fun t z => f t z * g t z) := by
  induction n generalizing f g with
  | zero => exact TimeReg.of_base (fun _ _ ha hT => (h.base ha hT).mul (k.base ha hT))
  | succ n ih =>
    obtain ⟨u,du,hu⟩ := h.step
    obtain ⟨v,dv,hv⟩ := k.step
    exact TimeReg.of_step (fun _ _ ha hT => (h.base ha hT).mul (k.base ha hT))
      (fun t ht z hz => (du t ht z hz).mul (dv t ht z hz))
      ((ih hu k.down).add (ih h.down hv))

theorem TimeReg.const_mul (h : TimeReg n f) (c : ℝ) : TimeReg n (fun t z => c * f t z) :=
  (TimeReg.const n c).mul h

theorem TimeReg.neg (h : TimeReg n f) : TimeReg n (fun t z => -f t z) := by
  simpa only [neg_one_mul] using h.const_mul (-1)

theorem TimeReg.pow (h : TimeReg n f) (m : ℕ) : TimeReg n (fun t z => (f t z)^m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact TimeReg.const n 1
  | succ m ih =>
    simp only [pow_succ]
    exact ih.mul h

theorem TimeReg.inv (h : TimeReg n f)
    (hp : ∀ t, 0 < t → ∀ z ∈ Icc (0:ℝ) 1, 0 < f t z) :
    TimeReg n (fun t z => (f t z)⁻¹) := by
  have hc {v : ℝ → ℝ → ℝ} (hv : ArcLocal v)
      (hpos : ∀ t, 0 < t → ∀ z ∈ Icc (0:ℝ) 1, 0 < v t z) :
      ArcLocal (fun t z => (v t z)⁻¹) := by
    intro a T ha hT
    exact (hv ha hT).inv₀ (fun p h₀ => (hpos p.1 (ha.trans_le h₀.1.1) p.2 h₀.2).ne')
  induction n with
  | zero => exact TimeReg.of_base (hc h.base hp)
  | succ n ih =>
    obtain ⟨u,du,hu⟩ := h.step
    refine TimeReg.of_step (hc h.base hp) ?_ (hu.neg.mul ((ih h.down).pow 2))
    intro t ht z hz
    apply ((du t ht z hz).inv (hp t ht z hz).ne').congr_deriv
    rw [div_eq_mul_inv,inv_pow]

theorem TimeReg.primitive (h : TimeReg n f) :
    TimeReg n (fun t z => ∫ y in (0:ℝ)..z, f t y) := by
  have hc {v : ℝ → ℝ → ℝ} (hv : ArcLocal v) :
      ArcLocal (fun t z => ∫ y in (0:ℝ)..z, v t y) := by
    intro a T ha hT
    exact arc_param_cont (hv ha hT) ⟨le_rfl,zero_le_one⟩
  induction n generalizing f with
  | zero => exact TimeReg.of_base (hc h.base)
  | succ n ih =>
    obtain ⟨u,du,hu⟩ := h.step
    refine TimeReg.of_step (hc h.base) ?_ (ih hu)
    intro t ht z hz
    have ha : 0 < t/2 := by positivity
    have hi : t ∈ Ioo (t/2) (t+1) := ⟨by linarith,by linarith⟩
    have hT := (hi.1.trans hi.2).le
    exact arc_param (h.base ha hT) (hu.base ha hT)
      (fun r hr => du r (ha.trans hr.1)) hi ⟨le_rfl,zero_le_one⟩ hz

theorem TimeReg.eval (h : TimeReg n f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    TimeReg n (fun t _ => f t x) := by
  have hc {v : ℝ → ℝ → ℝ} (hv : ArcLocal v) : ArcLocal (fun t _ => v t x) := by
    intro a T ha hT
    have hp : Continuous (fun p : ℝ × ℝ => (p.1,x)) := continuous_fst.prodMk continuous_const
    exact (hv ha hT).comp hp.continuousOn (fun _ h₀ => ⟨h₀.1,hx⟩)
  induction n generalizing f with
  | zero => exact TimeReg.of_base (hc h.base)
  | succ n ih =>
    obtain ⟨u,du,hu⟩ := h.step
    exact TimeReg.of_step (hc h.base) (fun t ht _ _ => du t ht x hx) (ih hu)

theorem TimeReg.one (h : TimeReg n f) : TimeReg n (fun t _ => f t 1) :=
  h.eval ⟨zero_le_one,le_rfl⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.static
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.const
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.add
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.sub
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.mul
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.const_mul
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.neg
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.pow
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.inv
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.primitive
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.eval
#print axioms LengthGrowth.RotatingFront.Rows.Join.TimeReg.one

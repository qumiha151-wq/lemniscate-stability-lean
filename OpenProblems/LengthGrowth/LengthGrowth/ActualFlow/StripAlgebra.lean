import LengthGrowth.ActualFlow.StripLower

/-! Addition, subtraction and Leibniz multiplication of spatial strips.
The endpoint bits are computed independently by parity. Differentiation
of either factor toggles the same product bit at each end. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

theorem StripZero.add (h : StripZero a T i j f) (h' : StripZero a T i j g) :
    StripZero a T i j (f+g) := by
  refine ⟨h.cont.add h'.cont,?_,?_⟩
  · intro hi t ht
    simp only [Pi.add_apply,h.left hi t ht,h'.left hi t ht,add_zero]
  · intro hj t ht
    simp only [Pi.add_apply,h.right hj t ht,h'.right hj t ht,add_zero]

theorem StripZero.sub (h : StripZero a T i j f) (h' : StripZero a T i j g) :
    StripZero a T i j (f-g) := by
  refine ⟨h.cont.sub h'.cont,?_,?_⟩
  · intro hi t ht
    simp only [Pi.sub_apply,h.left hi t ht,h'.left hi t ht,sub_zero]
  · intro hj t ht
    simp only [Pi.sub_apply,h.right hj t ht,h'.right hj t ht,sub_zero]

private theorem strip_xor_zero {x y : ℝ} (hx : i = true → x = 0) (hy : j = true → y = 0)
    (hp : (i ^^ j) = true) : x*y = 0 := by
  have he : i = true ∨ j = true := by cases i <;> cases j <;> simp_all
  exact mul_eq_zero.mpr (he.imp hx hy)

theorem StripZero.mul (h : StripZero a T i j f) (h' : StripZero a T k m g) :
    StripZero a T (i ^^ k) (j ^^ m) (f*g) := by
  refine ⟨h.cont.mul h'.cont,?_,?_⟩
  · intro hp t ht
    exact strip_xor_zero (fun hi => h.left hi t ht) (fun hk => h'.left hk t ht) hp
  · intro hp t ht
    exact strip_xor_zero (fun hj => h.right hj t ht) (fun hm => h'.right hm t ht) hp

theorem Strip.zero (a T : ℝ) (n : ℕ) (i j : Bool) : Strip a T n i j 0 := by
  induction n generalizing i j with
  | zero =>
    exact (show StripZero a T i j 0 from
      ⟨continuousOn_const,fun _ _ _ => rfl,fun _ _ _ => rfl⟩)
  | succ n ih =>
    refine Strip.of_step ⟨continuousOn_const,fun _ _ _ => rfl,fun _ _ _ => rfl⟩ ?_
      (ih (!i) (!j))
    exact fun _ _ z _ => (hasDerivAt_const z (0:ℝ)).hasDerivWithinAt

theorem Strip.constant (a T : ℝ) (n : ℕ) {c : ℝ → ℝ} (hc : Continuous c) :
    Strip a T n false false (fun t _ => c t) := by
  have hb : StripZero a T false false (fun t _ => c t) :=
    ⟨(hc.comp continuous_fst).continuousOn,by simp,by simp⟩
  cases n with
  | zero => exact hb
  | succ n =>
    exact Strip.of_step hb (fun t _ z _ => (hasDerivAt_const z (c t)).hasDerivWithinAt)
      (Strip.zero a T n true true)

theorem Strip.add (h : Strip a T n i j f) (h' : Strip a T n i j g) :
    Strip a T n i j (f+g) := by
  induction n generalizing i j f g with
  | zero => exact h.base.add h'.base
  | succ n ih =>
    obtain ⟨f',df,hf⟩ := h.step
    obtain ⟨g',dg,hg⟩ := h'.step
    exact Strip.of_step (h.base.add h'.base) (fun t ht z hz =>
      (df t ht z hz).add (dg t ht z hz)) (ih hf hg)

theorem Strip.sub (h : Strip a T n i j f) (h' : Strip a T n i j g) :
    Strip a T n i j (f-g) := by
  induction n generalizing i j f g with
  | zero => exact h.base.sub h'.base
  | succ n ih =>
    obtain ⟨f',df,hf⟩ := h.step
    obtain ⟨g',dg,hg⟩ := h'.step
    exact Strip.of_step (h.base.sub h'.base) (fun t ht z hz =>
      (df t ht z hz).sub (dg t ht z hz)) (ih hf hg)

theorem Strip.mul (h : Strip a T n i j f) (h' : Strip a T n k m g) :
    Strip a T n (i ^^ k) (j ^^ m) (f*g) := by
  induction n generalizing i j k m f g with
  | zero => exact h.base.mul h'.base
  | succ n ih =>
    obtain ⟨f',df,hf⟩ := h.step
    obtain ⟨g',dg,hg⟩ := h'.step
    have hu := ih hf h'.down
    have hv := ih h.down hg
    have l (p q : Bool) : ((!p) ^^ q) = !(p ^^ q) := by cases p <;> cases q <;> rfl
    have r (p q : Bool) : (p ^^ (!q)) = !(p ^^ q) := by cases p <;> cases q <;> rfl
    rw [l,l] at hu
    rw [r,r] at hv
    exact Strip.of_step (h.base.mul h'.base) (fun t ht z hz =>
      (df t ht z hz).mul (dg t ht z hz)) (hu.add hv)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.zero
#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.constant
#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.add
#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.sub
#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.mul


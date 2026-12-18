import SolitonClassification.Preparation.Boxes

/-! # Parametrizing sections and open strips -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : Set E} {D : Set V} {f : E → V} {g : V → W} {r s : E → ℝ}

def sheet (A : Set E) (r : E → ℝ) := {z : E × ℝ | z.1∈A ∧ z.2=r z.1}

def strip (A : Set E) (r s : E → ℝ) :=
  {z : E × ℝ | z.1∈A ∧ z.2∈Ioo (r z.1) (s z.1)}

theorem Box.sheet (h : Box n A) (k : LocalMap r A) : Box n (sheet A r) := by
  refine h.mapTo ((LocalMap.id A).pair k) (local_of_smooth contDiff_fst) ?_ (fun _ _ => rfl)
  ext z
  exact ⟨by rintro ⟨x,w,rfl⟩;exact ⟨w,rfl⟩,fun w => ⟨_,w.1,Prod.ext rfl w.2.symm⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem strip_const (A : Set E) (a b : ℝ) :
    strip A (fun _ => a) (fun _ => b)=A ×ˢ Ioo a b := rfl

def slide (r s : E → ℝ) (z : E × ℝ) := (z.1,r z.1+(s z.1-r z.1)*z.2)
def unslide (r s : E → ℝ) (z : E × ℝ) := (z.1,(z.2-r z.1)/(s z.1-r z.1))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem undo_slide (v : ∀ x∈A,r x<s x) (z : E × ℝ) (k : z∈A ×ˢ Ioo (0:ℝ) 1) :
    unslide r s (slide r s z)=z := by
  simp [unslide,slide,mul_div_cancel_left₀ _ (sub_pos.mpr (v _ k.1)).ne']

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : Set E} {D : Set V} {f : E → V} {g : V → W} {r s : E → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem slide_range (v : ∀ x∈A,r x<s x) :
    slide r s '' (A ×ˢ Ioo (0:ℝ) 1)=strip A r s := by
  ext z
  constructor
  · rintro ⟨⟨x,t⟩,⟨i,k⟩,rfl⟩
    have d : 0<s x-r x := sub_pos.mpr (v x i)
    refine ⟨i,lt_add_of_pos_right _ (mul_pos d k.1),?_⟩
    change r x+(s x-r x)*t<s x
    linarith only [mul_lt_mul_of_pos_left k.2 d]
  · rintro ⟨i,k⟩
    have d := sub_pos.mpr (v _ i)
    refine ⟨unslide r s z,⟨i,div_pos (sub_pos.mpr k.1) d,
      (div_lt_one d).mpr (sub_lt_sub_right k.2 _)⟩,?_⟩
    simp [slide,unslide,mul_div_cancel₀ _ d.ne']

theorem lift_fst {B : Set (E × ℝ)} (k : LocalMap r A) (v : MapsTo Prod.fst B A) :
    LocalMap (fun z => r z.1) B :=
  k.comp (local_of_smooth contDiff_fst) v

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : Set E} {D : Set V} {f : E → V} {g : V → W} {r s : E → ℝ}

theorem Box.gap (h : Box n A) (l : LocalMap r A) (u : LocalMap s A)
    (v : ∀ x∈A,r x<s x) : Box (n+1) (strip A r s) := by
  refine h.cylinder.mapTo (v:=unslide r s) ?_ ?_ (slide_range v) (undo_slide v)
  · have p : MapsTo Prod.fst (A ×ˢ Ioo (0:ℝ) 1) A := fun _ e => e.1
    exact (local_of_smooth contDiff_fst).pair ((lift_fst l p).add
      (((lift_fst u p).sub (lift_fst l p)).mul (local_of_smooth contDiff_snd)))
  · have p : MapsTo Prod.fst (strip A r s) A := fun _ e => e.1
    exact (local_of_smooth contDiff_fst).pair
      (((local_of_smooth contDiff_snd).sub (lift_fst l p)).div
        ((lift_fst u p).sub (lift_fst l p)) (fun _ e => (sub_pos.mpr (v _ e.1)).ne'))

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.Box.sheet
#print axioms ClosedSimilarity.Preparation.strip_const
#print axioms ClosedSimilarity.Preparation.undo_slide
#print axioms ClosedSimilarity.Preparation.slide_range
#print axioms ClosedSimilarity.Preparation.lift_fst
#print axioms ClosedSimilarity.Preparation.Box.gap

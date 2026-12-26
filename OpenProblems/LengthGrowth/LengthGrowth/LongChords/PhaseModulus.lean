import LengthGrowth.LongChords.PhaseBalance

/-! # Quadratic control of spatial derivatives at regular times -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}
variable {U : ℝ → ℝ → ℝ}

structure Spatial (P : ℝ) (G : Set ℝ) (D : ℝ → ℝ) (X U : ℝ → ℝ → ℝ) : Prop where
  ac : ∀ s∈G,AbsolutelyContinuousOnInterval (U s) 0 P
  loop : ∀ s∈G, U s P=U s 0
  control : ∀ s∈G,Tested P (D s) (fun x => -2*U s x)
  derivative : ∀ t∈G,∀ᵐ s,s∈uIoc 0 P → deriv (X t) s=U t s

def gap (P : ℝ) (f g : ℝ → ℝ) := normSq P (fun x => f x-g x)

theorem gap_symm (P : ℝ) (f g : ℝ → ℝ) : gap P f g=gap P g f := by
  unfold gap normSq
  apply intervalIntegral.integral_congr
  intro s _
  simp only [sub_sq_comm (f s) (g s)]

theorem gap_id (u : Sq P f) (v : Sq P g) :
    gap P f g=normSq P f+normSq P g-2*pair P f g := by
  unfold gap normSq pair
  rw [←intervalIntegral.integral_add u.2 v.2,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub (u.2.add v.2) ((u.prod v).const_mul _)]
  apply intervalIntegral.integral_congr
  intro s _
  ring

theorem gap_pos (p : 0<P) (f g : ℝ → ℝ) : 0≤gap P f g :=
  intervalIntegral.integral_nonneg p.le fun _ _ => sq_nonneg _

theorem gap_tri {x₀ : ℝ → ℝ} (p : 0<P) (u : ContinuousOn f (uIcc 0 P))
    (v : ContinuousOn g (uIcc 0 P)) (w : ContinuousOn x₀ (uIcc 0 P)) :
    gap P f g ≤ 2*gap P x₀ f+2*gap P x₀ g := by
  have a := Sq.of_cont (u.sub v)
  have b := Sq.of_cont (w.sub u)
  have c := Sq.of_cont (w.sub v)
  simp only [Pi.sub_def] at a b c
  unfold gap normSq
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (b.2.const_mul _) (c.2.const_mul _)]
  apply intervalIntegral.integral_mono_on p.le a.2 ((b.2.const_mul _).add (c.2.const_mul _))
  intro s _
  linarith only [sq_nonneg (2*x₀ s-f s-g s)]

end Time
end Phase

end

/-! ## Temporal bounds for the quadratic integral -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}
variable {U : ℝ → ℝ → ℝ}
variable (p : 0<P) (w : Clock a b G D N) (path₁ : Path P a b G N X V)
variable (u₁ : Spatial P G D X U)
include p w path₁ u₁

theorem Spatial.increment (i : s∈G) (j : t∈G) :
    2* |normSq P (U t)-normSq P (U s)-gap P (U s) (U t)| ≤
    |t-s| *D s+ |N t-N s| := by
  obtain ⟨e,l⟩ := u₁.control _ i
  have a := Ioo_subset_Icc_self (w.good i)
  have b := Ioo_subset_Icc_self (w.good j)
  have g := (u₁.ac _ i).const_mul (-2)
  have m : -2*U s P= -2*U s 0 := by rw [u₁.loop _ i]
  have k := path₁.diff p e a b
  rw [parts g m (path₁.spatial _ b) (path₁.loop _ j) (u₁.derivative _ j),
    parts g m (path₁.spatial _ a) (path₁.loop _ i) (u₁.derivative _ i)] at k
  rw [gap_id (Sq.of_cont (u₁.ac _ i).continuousOn) (Sq.of_cont (u₁.ac _ j).continuousOn)]
  have r (t) : pair P (fun x => -2*U s x) (U t)= -2*pair P (U s) (U t) := by
    simp only [pair,mul_assoc,intervalIntegral.integral_const_mul]
  rw [r,r,show pair P (U s) (U s)=normSq P (U s) by simp only [pair,normSq,sq]] at k
  rw [show normSq P (U t)-normSq P (U s)-
        (normSq P (U s)+normSq P (U t)-2*pair P (U s) (U t)) =
        -(-2*pair P (U s) (U t))- -(-2*normSq P (U s)) by ring]
  exact k.trans (add_le_add_left (mul_le_mul_of_nonneg_left l (abs_nonneg _)) _)

theorem Spatial.steps : Steps G D N (fun t => normSq P (U t)) := by
  intro s i t j l
  have h := u₁.increment p w path₁ i j
  have k := u₁.increment p w path₁ j i
  have e := sub_nonneg.mpr (w.rise.monotoneOn i j l)
  have r := sub_nonneg.mpr l
  rw [abs_sub_comm s,abs_sub_comm (N s),abs_of_nonneg e,abs_of_nonneg r] at k
  rw [abs_of_nonneg e,abs_of_nonneg r] at h
  have hs := mul_nonneg r (zero_le_one.trans (w.pos s))
  have ht := mul_nonneg r (zero_le_one.trans (w.pos t))
  apply abs_le.mpr
  constructor
  · linarith only [neg_le_abs (normSq P (U t)-normSq P (U s)-gap P (U s) (U t)),
      gap_pos p (U s) (U t),h,hs,ht,e]
  linarith only [neg_le_abs (normSq P (U s)-normSq P (U t)-gap P (U t) (U s)),
    gap_pos p (U t) (U s),k,hs,ht,e]

end Time
end Phase

end

/-! ## A modulus controlled by the time primitive on regular slices -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}
variable {U : ℝ → ℝ → ℝ}
variable (p : 0<P) (w : Clock a b G D N) (path₁ : Path P a b G N X V)
variable (u₁ : Spatial P G D X U)
include p w path₁ u₁

theorem Spatial.ordered (i : s∈G) (j : t∈G) (h : s<t) :
    gap P (U s) (U t)≤48*(N t-N s) := by
  obtain ⟨r,k,⟨l,m⟩,e⟩ := w.pick (w.good i) (w.good j) h
  have y := w.rise.monotoneOn i k l
  have z := w.rise.monotoneOn k j m
  have d := zero_le_one.trans (w.pos r)
  have a := u₁.increment p w path₁ k i
  have b := u₁.increment p w path₁ k j
  rw [abs_sub_comm s,abs_sub_comm (N s),abs_of_nonneg (sub_nonneg.mpr l),
    abs_of_nonneg (sub_nonneg.mpr y)] at a
  rw [abs_of_nonneg (sub_nonneg.mpr m),abs_of_nonneg (sub_nonneg.mpr z)] at b
  have q := u₁.steps p w path₁
  have g := w.bound q i k l
  have f := w.bound q k j m
  have a₀ := (abs_le.mp ((le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr a)).1
  have b₀ := (abs_le.mp ((le_div_iff₀' (by norm_num : (0:ℝ)<2)).mpr b)).1
  have t₁ := gap_tri p (u₁.ac _ i).continuousOn (u₁.ac _ j).continuousOn (u₁.ac _ k).continuousOn
  linarith only [a₀,b₀,e,t₁,(abs_le.mp g).1,(abs_le.mp f).2,y,z]

theorem Spatial.modulus (i : s∈G) (j : t∈G) :
    gap P (U s) (U t)≤48* |N s-N t| := by
  rcases lt_trichotomy s t with l|rfl|l
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (w.rise i j l).le)]
    exact u₁.ordered p w path₁ i j l
  · simp [gap,normSq]
  rw [gap_symm,abs_of_nonneg (sub_nonneg.mpr (w.rise j i l).le)]
  exact u₁.ordered p w path₁ j i l

end Time
end Phase

end

/-! ## Completing the curve of derivatives at all physical times -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Time
variable {G : Set ℝ} {N D : ℝ → ℝ}
variable {X Y V : ℝ → ℝ → ℝ} {β : ℝ} {Z : ℝ → Slice P}
variable {U : ℝ → ℝ → ℝ}

variable {H : Type*} [MetricSpace H] [CompleteSpace H]
variable (w : Clock a b G D N)
include w
theorem Clock.near (i : t∈Icc a b) : Tendsto N (𝓝[G] t) (𝓝 (N t)) := by
  apply (w.ac.continuousOn _ (show t∈uIcc a b by rwa [uIcc_of_le w.span.le])).mono
  rw [uIcc_of_le w.span.le]
  exact w.good.trans Ioo_subset_Icc_self

theorem Clock.fills (i : t∈Icc a b) : (𝓝[G] t).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (w.dense i)

theorem Clock.complete (F : ℝ → H)
    (v : ∀ s∈G,∀ t∈G, dist (F s) (F t)^2≤48* |N s-N t|) :
    ∃ L : ℝ → H,ContinuousOn L (Icc a b) ∧ EqOn L F G ∧
    ∀ s∈Icc a b,∀ t∈Icc a b, dist (L s) (L t)^2≤48* |N s-N t| := by
  have : Nonempty H := ⟨F 0⟩
  let L (t : ℝ) := (𝓝[G] t).limUnder F
  have z (t) (i : t∈Icc a b) : Tendsto F (𝓝[G] t) (𝓝 (L t)) := by
    have := w.fills i
    apply tendsto_nhds_limUnder
    rw [←cauchy_map_iff_exists_tendsto,Metric.cauchy_iff]
    refine ⟨inferInstance,?_⟩
    intro ε e
    have n : {s | s∈G ∧ dist (N s) (N t)<ε^2/96}∈𝓝[G] t :=
      inter_mem self_mem_nhdsWithin ((w.near i) (Metric.ball_mem_nhds _ (by positivity)))
    refine ⟨_,image_mem_map n,?_⟩
    rintro _ ⟨s,⟨j,l⟩,rfl⟩ _ ⟨u,⟨k,m⟩,rfl⟩
    have b := dist_triangle_right (N s) (N u) (N t)
    rw [Real.dist_eq] at b
    nlinarith only [l,m,b,v s j u k,e,dist_nonneg (x:=F s) (y:=F u)]
  have r (s) (i : s∈Icc a b) (t) (j : t∈Icc a b) :
      dist (L s) (L t)^2≤48* |N s-N t| := by
    have := w.fills i
    have := w.fills j
    apply le_of_tendsto_of_tendsto (((z s i).dist tendsto_const_nhds).pow 2)
      (tendsto_const_nhds.mul ((w.near i).sub tendsto_const_nhds).abs)
    filter_upwards [self_mem_nhdsWithin] with x h
    apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.dist (z t j)).pow 2)
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (w.near j)).abs)
    filter_upwards [self_mem_nhdsWithin] with y g
    exact v x h y g
  refine ⟨L,?_,?_,r⟩
  · intro s i
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have n := w.ac.continuousOn
    rw [uIcc_of_le w.span.le] at n
    filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp (n s i) (ε^2/48)
      (by positivity)] with t j l
    rw [Real.dist_eq] at l
    nlinarith only [r t j s i,l,e,dist_nonneg (x:=L t) (y:=L s)]
  · intro s i
    have n := z s (Ioo_subset_Icc_self (w.good i))
    apply dist_le_zero.mp
    have := w.fills (Ioo_subset_Icc_self (w.good i))
    have d := le_of_tendsto_of_tendsto (((n.dist (tendsto_const_nhds (x:=F s)))).pow 2)
      (tendsto_const_nhds.mul ((w.near (Ioo_subset_Icc_self (w.good i))).sub
        (tendsto_const_nhds (x:=N s))).abs)
      (show ∀ᶠ t in 𝓝[G] s, dist (F t) (F s)^2≤48* |N t-N s| from
        eventually_mem_nhdsWithin.mono fun t j => v t j s i)
    simp only [sub_self,abs_zero,mul_zero] at d
    nlinarith only [d]

end Time
end Phase

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Phase.Time.gap_id
#print axioms LengthGrowth.LongChords.Phase.Time.gap_tri
#print axioms LengthGrowth.LongChords.Phase.Time.Spatial.increment
#print axioms LengthGrowth.LongChords.Phase.Time.Spatial.steps
#print axioms LengthGrowth.LongChords.Phase.Time.Spatial.modulus
#print axioms LengthGrowth.LongChords.Phase.Time.Clock.complete

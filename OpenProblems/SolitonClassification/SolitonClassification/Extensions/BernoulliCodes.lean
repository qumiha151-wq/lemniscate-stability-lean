import SolitonClassification.Extensions.CircleCodes
import SolitonClassification.Third.Theorem

/-! # The canonical signature and unique image key of Bernoulli's lemniscate -/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology ComplexConjugate
namespace ClosedSimilarity.Extensions

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.ShapeMoments.Images
open ClosedSimilarity.Preparation ClosedSimilarity.Families
open Marked
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

open BernoulliGeometry

def eight : Marked := ⟨Minimum.lemniscate,15/2,0,0,0,Minimum.lemniscate_law⟩

def eightKey (d : ℝ) : Quad := ![0,3/d,0,-d]

def eightCode (d : ℝ) : Signature :=
  Shooting.attach (eightKey d) (d*arc (2*π))

theorem height_range (u : ℝ) : |height u|≤1 := by
  rw [height,abs_div,abs_of_pos (BernoulliGeometry.root_pos _),div_le_iff₀ (BernoulliGeometry.root_pos _),one_mul]
  exact (abs_sin_le_one u).trans (one_le_sqrt.mpr (by nlinarith [sq_nonneg (cos u)]))

theorem tip (s : ℝ) (h : height (angle s)^2=1) :
    eight.along s=0 ∧ eight.across s= -(15/2)*height (angle s) := by
  let u := angle s
  have g : cos u=0 := by
    change height u^2=1 at h
    rw [height,div_pow,div_eq_iff (pow_ne_zero 2 (BernoulliGeometry.root_pos _).ne'),one_mul,BernoulliGeometry.root_sq] at h
    nlinarith only [h,sin_sq_add_cos_sq u]
  have p : BernoulliGeometry.phase (angle s)=1 := by
    change BernoulliGeometry.phase u=1
    simp [BernoulliGeometry.phase,root,g]
  have x : beta (angle s)=(height (angle s):ℂ) := by rw [beta,p,mul_one]
  have t : BernoulliGeometry.tangent (angle s)=Complex.I := by
    rw [BernoulliGeometry.tangent,p,one_pow,mul_one]
  simp only [along,Marked.across,ax,ay,eight,Minimum.lemniscate,x,t,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  constructor <;> ring

theorem forward_tip : height (angle (arc (π/2)))=1 := by
  simp [angle_arc,height,root]

theorem eight_top : eight.TopAt (arc (π/2)) := by
  intro t
  change 3*height (angle t)≤3*height (angle (arc (π/2))) ∧
    (3*height (angle t)=3*height (angle (arc (π/2))) → _)
  rw [forward_tip]
  refine ⟨mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (height_range _)) (by norm_num),?_⟩
  intro e
  have a : height (angle t)=1 := by linarith only [e]
  obtain ⟨l,u⟩ := tip t (by rw [a,one_pow])
  obtain ⟨w,y⟩ := tip (arc (π/2)) (by rw [forward_tip,one_pow])
  rw [l,w,u,y,a,forward_tip]
  exact ⟨le_rfl,fun _ => le_rfl⟩

variable {d : ℝ}

theorem eight_read (hd : 0<d) (r : d^4=15/2) :
    readAt eight (arc (π/2)) d=eightCode d := by
  obtain ⟨l,u⟩ := tip (arc (π/2)) (by rw [forward_tip,one_pow])
  rw [readAt,l,u,forward_tip]
  change ![d*arc (2*π),0/d^4,3*height (angle (arc (π/2)))/d,0/d^3,
    (-(15/2)*1)/d^3]= ![d*arc (2*π),0,3/d,0,-d]
  have e : (-(15/2)*1)/d^3= -d := by
    rw [div_eq_iff (pow_ne_zero _ hd.ne')]
    linarith only [r]
  rw [e,forward_tip,zero_div,mul_one,zero_div]

theorem eight_classified (hd : 0<d) (r : d^4=15/2) :
    Canonical (eightCode d) ∧ Describes (eightCode d) Minimum.lemniscate ∧
    action (eightCode d)=36*π ∧ Primitive (eightKey d) (d*arc (2*π)) := by
  have k := code_at hd (m:=eight) r eight_top (fun _ => rfl)
  rw [eight_read hd r] at k
  have l : bendingAction Minimum.lemniscate=36*π := by
    have l := Minimum.lemniscate_product
    rw [Turning.Physical.bending,ClosedUnitFrenetCurve.positionCurvature_eq] at l
    exact l
  have e : action (eightCode d)=36*π :=
    (action_intrinsic ⟨k.1.1,k.1.2.1⟩ k.2).trans l
  have w := Third.primitive_before_double k.1 (e.trans_lt Third.double_bound)
  rw [prime,eightCode,cut_attach] at w
  exact ⟨k.1,k.2,e,w⟩

theorem eight_lengths (hd : 0<d) (r : d^4=15/2) (L : ℝ) :
    Canonical (Shooting.attach (eightKey d) L) ↔
      ∃! n : ℕ,0<n ∧ L=n*(d*arc (2*π)) :=
  unique_cover (eight_classified hd r).2.2.2 L

theorem eight_cover (hd : 0<d) (r : d^4=15/2) (n : ℕ) (h : 0<n) :
    Canonical (repeatCode (eightCode d) n) ∧
    Describes (repeatCode (eightCode d) n) (Third.traverse Minimum.lemniscate n h) ∧
    action (repeatCode (eightCode d) n) = n^2*(36*π) := by
  obtain ⟨a,b,v,_⟩ := eight_classified hd r
  have z := Third.primitive_before_double a (v.trans_lt Third.double_bound)
  refine ⟨repeat_canonical z _ h,?_,by rw [Third.cover_action a,v]⟩
  obtain ⟨s,k,i,g,j⟩ := b
  refine ⟨s,k,i,?_,?_⟩
  · change n*Minimum.lemniscate.period=k*(n*eightCode d 0)
    rw [g]; ring
  · rw [repeatCode,same_route (resize_cut (eightCode d) (n*eightCode d 0))]
    exact j

theorem signed_direction (i : Direction) {m : Marked} {s : ℝ}
    (hd : 0<d) (r : d^4=m.dil) (a : (signed i m).TopAt s) (k : m.Reduced) :
    HasDirection m.curve (Shooting.cut (readAt (signed i m) s d)) i := by
  have e := standard_shift hd (m:=signed i m) r a (signed_reduced i _ k)
  refine ⟨_,e,congrArg Shooting.cut (read_shift _ _ hd),
    -s*d,way i*d,mul_ne_zero (way_ne _) hd.ne',?_,fun t => ?_⟩
  · rw [mul_pos_iff_of_pos_right hd,way_positive]
  change m.curve.k t=way i*d*(hand i*(hand i*(way i*m.curve.k
    (way i*old s d (-s*d+way i*d*t)))/d))
  have w : old s d (-s*d+way i*d*t)=way i*t := by
    rw [old]
    field_simp
    ring
  rw [w,twice,←mul_div_assoc,twice_hand,mul_assoc,mul_div_cancel₀ _ hd.ne',twice]

def extremum (i : Direction) (s : ℝ) :=
  hand i*(way i*height (angle (way i*s)))

theorem extremum_bound (i : Direction) (t : ℝ) : extremum i t≤1 := by
  have e : extremum i t^2=height (angle (way i*t))^2 := by
    rw [extremum,mul_pow,hand_sq,mul_pow,way_sq,one_mul,one_mul]
  obtain ⟨l,r⟩ := abs_le.mp (height_range (angle (way i*t)))
  nlinarith only [e,l,r]

theorem extremum_exists (i : Direction) : ∃ s,extremum i s=1 := by
  have e : (hand i*way i)^2=1 := by rw [mul_pow,hand_sq,way_sq,one_mul]
  have cases : hand i*way i=1 ∨ hand i*way i= -1 := by
    exact (sq_eq_one_iff).mp e
  rcases cases with h|h
  · exact ⟨way i*arc (π/2),by rw [extremum,twice,forward_tip,mul_one,h]⟩
  · refine ⟨way i*arc (-(π/2)),?_⟩
    have n : height (angle (arc (-(π/2))))= -1 := by
      simp [angle_arc,height,root]
    rw [extremum,twice,n,←mul_assoc,h,neg_mul_neg,one_mul]

theorem signed_k (i : Direction) (t : ℝ) :
    (signed i eight).curve.k t=3*extremum i t := by
  change hand i*(way i*(3*height (angle (way i*t))))=_
  rw [extremum]; ring

theorem signed_tip (i : Direction) (s : ℝ) (h : extremum i s=1) :
    (signed i eight).along s=0 ∧ (signed i eight).across s= -(15/2) := by
  have u : height (angle (way i*s))^2=1 := by
    have g := congrArg (fun x : ℝ => x^2) h
    simpa only [extremum,mul_pow,hand_sq,way_sq,one_pow,one_mul] using g
  obtain ⟨l,r⟩ := tip _ u
  rw [signed_along,signed_across,l,r,mul_zero]
  refine ⟨rfl,?_⟩
  unfold extremum at h
  linear_combination -(15/2)*h

theorem signed_top (i : Direction) (s : ℝ) (h : extremum i s=1) :
    (signed i eight).TopAt s := by
  intro t
  rw [signed_k,signed_k,h]
  refine ⟨mul_le_mul_of_nonneg_left (extremum_bound i t) (by norm_num),?_⟩
  intro e
  have a : extremum i t=1 := by linarith only [e]
  rw [(signed_tip i s h).1,(signed_tip i s h).2,(signed_tip i t a).1,(signed_tip i t a).2]
  exact ⟨le_rfl,fun _ => le_rfl⟩

theorem eight_direction (hd : 0<d) (r : d^4=15/2) (i : Direction) :
    HasDirection Minimum.lemniscate (eightKey d) i := by
  obtain ⟨s,w⟩ := extremum_exists i
  obtain ⟨l,g⟩ := signed_tip i s w
  have e : Shooting.cut (readAt (signed i eight) s d)=eightKey d := by
    rw [readAt,signed_k,w,l,g]
    change ![hand i*0/d^4,3*1/d,0/d^3,-(15/2)/d^3]=_
    have x : -(15/2)/d^3= -d := by
      rw [div_eq_iff (pow_ne_zero _ hd.ne')]
      linarith only [r]
    rw [mul_zero,zero_div,mul_one,zero_div,x]
    rfl
  rw [←e]
  exact signed_direction i hd r (signed_top i s w) (fun _ => rfl)

/-- All four orientation choices agree, despite the crossing.
The same statement applies to every positive number of traversals. -/
theorem eight_image (hd : 0<d) (r : d^4=15/2) :
    Candidates (Set.range (pos Minimum.lemniscate))={eightKey d} ∧
    ImageCode (eightKey d) (Set.range (pos Minimum.lemniscate)) ∧
    ∀ n : ℕ, ∀ h : 0<n,
      ImageCode (eightKey d) (Set.range (pos (Third.traverse Minimum.lemniscate n h))) := by
  have self : SelfSimilar Minimum.lemniscate := marked_flow eight
  have e : Candidates (Set.range (pos Minimum.lemniscate))={eightKey d} := by
    ext q
    constructor
    · intro h
      obtain ⟨i,g⟩ := has_direction self h
      exact direction_unique g (eight_direction hd r i)
    · rintro (rfl : q=eightKey d)
      exact direction_candidate self (eight_direction hd r (false,true))
  have k : ImageCode (eightKey d) (Set.range (pos Minimum.lemniscate)) := by
    rw [ImageCode,e]
    exact ⟨mem_singleton _,fun _ l => le_of_eq (congrArg toLex (mem_singleton_iff.mp l).symm)⟩
  exact ⟨e,k,fun _ _ => k⟩

/-- The numerical scale can be taken as two positive square roots. -/
def eightScale := √(√(15/2))

theorem eight_scale : 0<eightScale ∧ eightScale^4=15/2 := by
  unfold eightScale
  exact ⟨by positivity,by rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)]⟩

theorem bernoulli_code :
    (∀ q, Canonical q ∧ Describes q Minimum.lemniscate ↔ q=eightCode eightScale) ∧
    (∀ q, ImageCode q (Set.range (pos Minimum.lemniscate)) ↔ q=eightKey eightScale) ∧
    Primitive (eightKey eightScale) (eightScale*arc (2*π)) := by
  obtain ⟨hd,r⟩ := eight_scale
  obtain ⟨a,b,_,v⟩ := eight_classified hd r
  obtain ⟨e,k,_⟩ := eight_image hd r
  have u := (all_shapes Minimum.lemniscate).mp (marked_flow eight)
  exact ⟨fun q => ⟨fun f => u.unique f ⟨a,b⟩,by rintro rfl;exact ⟨a,b⟩⟩,
    fun q => ⟨fun f => mem_singleton_iff.mp (e ▸ f.1),by rintro rfl;exact k⟩,v⟩

end ClosedSimilarity.Extensions

#print axioms ClosedSimilarity.Extensions.height_range
#print axioms ClosedSimilarity.Extensions.eight_classified
#print axioms ClosedSimilarity.Extensions.eight_lengths
#print axioms ClosedSimilarity.Extensions.eight_cover
#print axioms ClosedSimilarity.Extensions.signed_direction
#print axioms ClosedSimilarity.Extensions.eight_direction
#print axioms ClosedSimilarity.Extensions.eight_image
#print axioms ClosedSimilarity.Extensions.bernoulli_code

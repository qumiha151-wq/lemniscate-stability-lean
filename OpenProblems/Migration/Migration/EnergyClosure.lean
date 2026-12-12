import Migration.EnergyRow

/-! Convolution preserves the integral lattice and row symmetry. -/

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit
set_option maxHeartbeats 1100000

theorem at_product (p q : Series) (k : Index) :
    convolve p q k = ∑ a ∈ p.support, p a*q (k-a) := by
  unfold convolve Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single (k-a)]
  · simp
  · intro b _ ne
    have h : a+b≠k := fun e => ne (by rw [←e]; abel)
    simp [h]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

def Integral (z : ℂ) : Prop := ∃ x y : ℤ, z.re=x ∧ z.im=y

theorem Integral.zero : Integral 0 := ⟨0,0,by simp⟩

theorem Integral.add {x y : ℂ} (a : Integral x) (b : Integral y) : Integral (x+y) := by
  obtain ⟨p,q,h,k⟩ := a
  obtain ⟨r,s,l,m⟩ := b
  exact ⟨p+r,q+s,by simp [h,k,l,m]⟩

theorem Integral.sub {x y : ℂ} (a : Integral x) (b : Integral y) : Integral (x-y) := by
  obtain ⟨p,q,h,k⟩ := a
  obtain ⟨r,s,l,m⟩ := b
  exact ⟨p-r,q-s,by simp [h,k,l,m]⟩

theorem Integral.mul {x y : ℂ} (a : Integral x) (b : Integral y) : Integral (x*y) := by
  obtain ⟨p,q,h,k⟩ := a
  obtain ⟨r,s,l,m⟩ := b
  exact ⟨p*r-q*s,p*s+q*r,by simp [h,k,l,m]⟩

theorem Integral.sum {ι : Type*} (s : Finset ι) {f : ι→ℂ} (h : ∀i,Integral (f i)) :
    Integral (∑ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem IntegerRows.add {p q : Series} (a : IntegerRows p) (b : IntegerRows q) :
    IntegerRows (p+q) := fun k => Integral.add (a k) (b k)

theorem IntegerRows.sub {p q : Series} (a : IntegerRows p) (b : IntegerRows q) :
    IntegerRows (p-q) := fun k => Integral.sub (a k) (b k)

theorem IntegerRows.product {p q : Series} (a : IntegerRows p) (b : IntegerRows q) :
    IntegerRows (convolve p q) := by
  intro k
  rw [at_product]
  exact Integral.sum _ (fun i => Integral.mul (a i) (b (k-i)))

theorem IntegerRows.scale_int {p : Series} (a : IntegerRows p) (c : ℤ) :
    IntegerRows (scale c p) := by
  intro k
  rw [scale,twist_apply]
  exact Integral.mul (show Integral (c:ℂ) from ⟨c,0,by simp⟩) (a k)

theorem SelfConj.add {p q : Series} (a : SelfConj p) (b : SelfConj q) :
    SelfConj (p+q) := by intro k; simp [a k,b k]

theorem SelfConj.sub {p q : Series} (a : SelfConj p) (b : SelfConj q) :
    SelfConj (p-q) := by intro k; simp [a k,b k]

theorem SelfConj.scale_int {p : Series} (a : SelfConj p) (c : ℤ) :
    SelfConj (scale c p) := by intro k; simp [scale,twist_apply,a k]

theorem mirror_mirror (a : Index) : mirror (mirror a) = a := by simp [mirror]

theorem SelfConj.product {p q : Series} (a : SelfConj p) (b : SelfConj q) :
    SelfConj (convolve p q) := by
  intro k
  rw [at_product,at_product,map_sum]
  refine Finset.sum_bij (fun i _ => mirror i) (fun _ h => mirror_mem a h) ?_ ?_ ?_
  · intro i _ j _ h
    simpa only [mirror_mirror] using congrArg mirror h
  · exact fun i h => ⟨mirror i,mirror_mem a h,mirror_mirror i⟩
  · intro i _
    have e : k-mirror i=mirror (mirror k-i) := by
      ext <;> simp [mirror]
      abel
    rw [map_mul,a,e,b,starRingEnd_self_apply,starRingEnd_self_apply]

end MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit
#print axioms MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit.SelfConj.product
#print axioms MigrationGeometry.RestartDuhamel.Laurent.EnergyDigit.IntegerRows.product

import Certify
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace F6.Geo.CertTest
open Finset Polynomial F6.Transfer
open scoped Classical
set_option maxHeartbeats 700000

variable {K : Type} [Field K] (s : Fin 1 → K)

/-- Row (1,s+ε). The three distinct labels are obtained by multiplying
(-(s+ε),1) by 0, 1, and ε. At degree zero two remain tied. -/
def shift (_i : Fin 1) (j : Fin 2) : K := if j = 0 then 0 else 1
def label (p : K[X]) : Label K 2 :=
  fun j => if j = 0 then -((C (s 0) + X) * p) else p
def three : Finset (Label K 2) := ({0,1,X} : Finset K[X]).image (label s)

theorem obs_zero (p : K[X]) (i : Fin 1) : obs s shift i (label s p) = 0 := by
  rw [Subsingleton.elim i 0]
  simp [obs,shift,label,Fin.sum_univ_two]

theorem label_inj : Function.Injective (label s) := by
  intro p q hpq
  simpa [label] using congrFun hpq 1

theorem three_card : (three s).card = 3 := by
  have hx : (1 : K[X]) ≠ X := by
    intro e
    have := congrArg (Polynomial.eval 0) e
    simp at this
  rw [three,card_image_of_injective _ (label_inj s)]
  simp [hx,Ne.symm (X_ne_zero (R:=K))]

theorem root_split : First (three s) 0 := by
  have h0 : label s 0 ∈ three s := mem_image_of_mem _ (by simp)
  have h1 : label s 1 ∈ three s := mem_image_of_mem _ (by simp)
  refine ⟨one_lt_card.mpr ⟨_,mem_image_of_mem _ h0,_,mem_image_of_mem _ h1,?_⟩,
    fun l hl => False.elim (Nat.not_lt_zero l hl)⟩
  intro h
  have he := congrArg (fun p : K[X] => p.coeff (1:Fin 2).val) h
  simp only [head_coeff] at he
  simp [label] at he

theorem inner_split : First (fiber (three s) 0 (headPoly 0 (label s 0))) 1 := by
  let T := fiber (three s) 0 (headPoly 0 (label s 0))
  have h0 : label s 0 ∈ T := mem_filter.mpr ⟨mem_image_of_mem _ (by simp),rfl⟩
  have hX : label s X ∈ T := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ (by simp),?_⟩
    simp [label,headPoly,Fin.sum_univ_two]
  refine ⟨one_lt_card.mpr ⟨_,mem_image_of_mem _ h0,_,mem_image_of_mem _ hX,?_⟩,?_⟩
  · intro h
    have he := congrArg (fun p : K[X] => p.coeff (1:Fin 2).val) h
    simp only [head_coeff] at he
    simp [label] at he
  · intro j hj a ha b hb
    rw [show j = 0 by omega]
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm

theorem active_full (x : Label K 2) (hx : x ∈ three s) :
    active (obs s shift) (three s) x = univ := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  ext i
  refine iff_of_true ((active_iff _ _ _ _).mpr ?_) (mem_univ i)
  by_cases h : p = 0
  · refine ⟨label s 1,mem_image_of_mem _ (by simp),
      (label_inj s).ne (by rw [h]; exact one_ne_zero),?_⟩
    rw [obs_zero,obs_zero]
  · refine ⟨label s 0,mem_image_of_mem _ (by simp),(label_inj s).ne (Ne.symm h),?_⟩
    rw [obs_zero,obs_zero]

/-- The requested leaf row is stored once per label even when paid twice
along the degree-zero and degree-one path. -/
theorem repeated_row [Algebra ℝ K] (hal : AlgebraicIndependent ℝ s) :
    Certified 1 2 [] [[0],[0],[0]] true := by
  obtain ⟨L,hl,cert⟩ := certify hal (by decide : 2 ≤ 2) shift (three s)
    (by rw [three_card]; decide)
  have hrow : rowList (univ : Finset (Fin 1)) = [0] := by
    have h : (univ : Finset (Fin 1)).toList.Perm [0] := by
      refine (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp)).mpr ?_
      intro x
      simp [Subsingleton.elim x 0]
    rw [rowList,List.perm_singleton.mp h]
    rfl
  have he : ((three s).toList.map (fun x => rowList (active (obs s shift) (three s) x))) =
      List.replicate (three s).toList.length [0] := by
    apply List.map_eq_replicate_iff.mpr
    intro x hx
    rw [active_full s x (mem_toList.mp hx),hrow]
  rw [he,length_toList,three_card] at hl
  rw [List.perm_replicate.mp hl] at cert
  exact cert

theorem positive : Certified 1 2 [] [[0],[0],[0]] true := by
  let F := FractionRing (Par 1 2)
  let j (i : Fin 1) : Coord 1 2 := (i,0)
  have hi : AlgebraicIndependent ℝ (coordinates (m:=1) (k:=2) F) := independent F
  exact repeated_row _ (hi.comp j (fun _ _ he => congrArg Prod.fst he))

theorem negative : ¬ Certified 2 2 [] [[0,1],[0,1]] true := by
  intro h
  apply no_collision (n:=1) (by decide : 2 ≤ 2) (by decide) (by decide) _ h
  simp

theorem certified_boundary : Separates 4 2 2 :=
  separate_certified (by decide) (by decide)

#print axioms obs_zero
#print axioms label_inj
#print axioms three_card
#print axioms root_split
#print axioms inner_split
#print axioms active_full
#print axioms repeated_row
#print axioms positive
#print axioms negative
#print axioms certified_boundary
end F6.Geo.CertTest

open F6.Geo
#print axioms rowList_nodup
#print axioms rowList_length
#print axioms rowList_mem
#print axioms indexed_profile
#print axioms flatten_fibers
#print axioms certify_subtree
#print axioms certify
#print axioms certified_strict
#print axioms certified_endpoint
#print axioms track_image
#print axioms clear_indexed
#print axioms real_certificates
#print axioms separate_certified
#check certify
#print Tracking
#check real_certificates
#check separate_certified

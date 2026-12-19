import Target

open Polynomial Finset
open scoped Classical

variable {V : Type} (G : SimpleGraph V)

noncomputable def ig (S : Finset V) := S.powerset.filter
  (fun s => ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v)
noncomputable def ip (S : Finset V) : Polynomial ℤ := ∑ s ∈ ig G S, X ^ s.card

lemma ipAdd [DecidableEq V] (x : V) (S B : Finset V) (hx : x ∉ S)
    (hb : ∀ y, y ∈ B ↔ y ∈ S ∧ ¬ G.Adj x y) :
    ip G (insert x S) = ip G S + X * ip G B := by
  have eq : ig G (insert x S) = ig G S ∪ (ig G B).image (insert x) := by
    ext t
    simp only [ig,mem_union,mem_image,mem_filter,mem_powerset]
    constructor
    · rintro ⟨hs,hi⟩
      by_cases h : x ∈ t
      · right
        refine ⟨t.erase x,⟨?_,?_⟩,insert_erase h⟩
        · intro y hy
          obtain ⟨ne,ht⟩ := mem_erase.mp hy
          exact (hb y).mpr ⟨(mem_insert.mp (hs ht)).resolve_left ne,hi x h y ht⟩
        · exact fun u hu v hv => hi u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
      left
      exact ⟨fun y hy => (mem_insert.mp (hs hy)).resolve_left (by rintro rfl; contradiction),hi⟩
    rintro (⟨hs,hi⟩|⟨s,⟨hs,hi⟩,rfl⟩)
    · exact ⟨hs.trans (subset_insert _ _),hi⟩
    have H : ∀ y ∈ s, y ∈ S ∧ ¬ G.Adj x y := fun y hy => (hb y).mp (hs hy)
    constructor
    · exact insert_subset_insert x (fun y hy => (H y hy).1)
    intro u hu v hv
    rcases mem_insert.mp hu with rfl|hu1 <;> rcases mem_insert.mp hv with rfl|hv1
    · simp
    · exact (H _ hv1).2
    · exact fun e => (H _ hu1).2 e.symm
    · exact hi _ hu1 _ hv1
  have hS : ∀ t ∈ ig G S, x ∉ t := fun _ ht h =>
    hx ((show _ ⊆ S from by simp only [ig,mem_filter,mem_powerset] at ht; exact ht.1) h)
  have hB : ∀ t ∈ ig G B, x ∉ t := fun _ ht h =>
    hx ((hb x).mp ((show _ ⊆ B from by simp only [ig,mem_filter,mem_powerset] at ht; exact ht.1) h)).1
  have dis : Disjoint (ig G S) ((ig G B).image (insert x)) := by
    rw [disjoint_left]
    intro t ht h
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    exact hS _ ht (mem_insert_self _ _)
  have inj : Set.InjOn (insert x : Finset V → Finset V) ↑(ig G B) := by
    intro t ht u hu e
    simpa [hB t ht,hB u hu] using congrArg (fun s : Finset V => s.erase x) e
  unfold ip
  rw [eq,sum_union dis,sum_image inj,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [card_insert_of_notMem (hB t ht),pow_succ,mul_comm]

lemma ipClique [DecidableEq V] (S U B : Finset V) (dis : Disjoint U S)
    (cl : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y)
    (nb : ∀ x ∈ U, ∀ y, y ∈ B ↔ y ∈ S ∧ ¬ G.Adj x y) :
    ip G (U ∪ S) = ip G S + (U.card : Polynomial ℤ) * X * ip G B := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    obtain ⟨hs,hd⟩ := disjoint_insert_left.mp dis
    have e := ih hd (fun a ha b h => cl a (mem_insert_of_mem ha) b (mem_insert_of_mem h))
      (fun a ha => nb a (mem_insert_of_mem ha))
    rw [insert_union,ipAdd G x _ B (by simp [hx,hs]),e,card_insert_of_notMem hx]
    · push_cast
      ring
    intro y
    rw [nb x (mem_insert_self _ _) y,mem_union]
    have j : y ∈ U → G.Adj x y := fun hy =>
      cl x (mem_insert_self _ _) y (mem_insert_of_mem hy) (by rintro rfl; contradiction)
    tauto

noncomputable def negGraph : SimpleGraph (Fin 276) where
  Adj x y := x ≠ y ∧ (20 ≤ x.val ∨ 20 ≤ y.val ∨ x.val / 5 = y.val / 5)
  symm := by constructor; intro x y h; exact ⟨Ne.symm h.1,by omega⟩
  loopless := by constructor; intro x; simp

noncomputable def pref (n : ℕ) := (univ : Finset (Fin 276)).filter (fun x => x.val < n)

lemma prefMem (n : ℕ) (x : Fin 276) : x ∈ pref n ↔ x.val < n := by simp [pref]

lemma prefCard (n : ℕ) (h : n ≤ 276) : (pref n).card = n := by
  have eq : pref n = univ.map (Fin.castLEEmb h) := by
    ext x
    rw [prefMem,mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val,hx⟩,mem_univ _,rfl⟩
    rintro ⟨i,_,rfl⟩
    exact i.isLt
  simp [eq]

lemma prefStep (n : ℕ) (hn : n < 4) :
    ip negGraph (pref (5*(n+1))) = (1+5*X)*ip negGraph (pref (5*n)) := by
  let A := pref (5*n)
  let D := pref (5*(n+1))
  have sub : A ⊆ D := by
    intro x hx
    simp only [A,D,prefMem] at *
    omega
  have hc : (D \ A).card = 5 := by
    rw [card_sdiff_of_subset sub]
    unfold D A
    rw [prefCard _ (by omega),prefCard _ (by omega)]
    omega
  have e := ipClique negGraph A (D \ A) A sdiff_disjoint
  have f : ∀ x ∈ D \ A, ∀ y ∈ D \ A, x ≠ y → negGraph.Adj x y := by
    simp only [D,A,mem_sdiff,prefMem,negGraph]
    intros
    constructor <;> omega
  have g : ∀ x ∈ D \ A, ∀ y, y ∈ A ↔ y ∈ A ∧ ¬ negGraph.Adj x y := by
    simp only [D,A,mem_sdiff,prefMem,negGraph]
    intros
    omega
  specialize e f g
  rw [sdiff_union_of_subset sub,hc] at e
  change ip negGraph D = (1+5*X)*ip negGraph A
  rw [e]
  push_cast
  ring

lemma ipNeg : ip negGraph univ = (1+5*X)^4 + 256*X := by
  have E : ip negGraph ∅ = 1 := by
    have z : ig negGraph ∅ = {∅} := by
      ext s
      simp only [ig,mem_filter,mem_powerset,subset_empty,mem_singleton]
      simp_all
    simp [ip,z]
  have H : ∀ n ≤ 4, ip negGraph (pref (5*n)) = (1+5*X)^n := by
    intro n
    induction n with
    | zero => simp [pref,E]
    | succ n ih =>
      intro h
      rw [prefStep _ (by omega),ih (by omega),pow_succ']
  have h := H 4 le_rfl
  change ip negGraph (pref 20) = _ at h
  have hc : (univ \ pref 20).card = 256 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,prefCard _ (by decide)]
  have e := ipClique negGraph (pref 20) (univ \ pref 20) ∅ sdiff_disjoint
  have f : ∀ x ∈ univ \ pref 20, ∀ y ∈ univ \ pref 20, x ≠ y → negGraph.Adj x y := by
    simp only [mem_sdiff,prefMem,negGraph]
    intros
    constructor <;> omega
  have g : ∀ x ∈ univ \ pref 20, ∀ y, y ∈ (∅ : Finset (Fin 276)) ↔
      y ∈ pref 20 ∧ ¬ negGraph.Adj x y := by
    intro x hx y
    have a := (mem_sdiff.mp hx).2
    rw [prefMem] at a
    constructor
    · simp
    rintro ⟨b,h⟩
    rw [prefMem] at b
    exact False.elim (h ⟨by omega,Or.inl (by omega)⟩)
  specialize e f g
  rw [sdiff_union_of_subset (subset_univ _),hc,h,E] at e
  simpa using e


noncomputable def negQ : Polynomial ℤ := 1 + C 275 * X - C 125 * X^2 + C 625 * X^3

lemma negFact : ip negGraph univ = (1+X)*negQ := by
  rw [ipNeg]
  norm_num [negQ]
  ring

lemma negCoeff : negQ.coeff 2 = -125 := by
  norm_num [negQ,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]

lemma negMult : rootMultiplicity (-1) (ip negGraph univ) = 1 := by
  have nq : ¬ negQ.IsRoot (-1) := by norm_num [IsRoot,negQ]
  have ne : (1+X)*negQ ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    norm_num [negQ] at this
  rw [negFact,rootMultiplicity_mul ne,rootMultiplicity_eq_zero nq,add_zero,
    show (1+X : Polynomial ℤ) = X - C (-1) by simp [add_comm],rootMultiplicity_X_sub_C]
  simp

lemma negDegree : (ip negGraph univ).natDegree = 4 := by
  have e : (1+5*X : Polynomial ℤ).natDegree = 1 := by
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · norm_num [natDegree_mul]
    norm_num [natDegree_mul]
  rw [ipNeg,natDegree_add_eq_left_of_natDegree_lt,natDegree_pow,e]
  rw [natDegree_pow,e]
  norm_num [natDegree_mul]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have gen : ∀ (W : Type) [Fintype W] (D : SimpleGraph W),
      rootMultiplicity (-1) (ip D univ) + 3 = (ip D univ).natDegree →
      ∀ q : Polynomial ℤ, ip D univ = (1+X)^rootMultiplicity (-1) (ip D univ) * q →
      0 < q.coeff 2 := by
    intro W inst D
    have eq : ∀ (dec : DecidablePred (fun s : Finset W =>
        ∀ u ∈ s, ∀ v ∈ s, ¬ D.Adj u v)),
        @Finset.filter (Finset W) (fun s => ∀ u ∈ s, ∀ v ∈ s, ¬ D.Adj u v)
          dec univ.powerset = ig D univ := by
      intro dec
      ext t
      simp only [ig,mem_filter]
    have hh := h W D
    dsimp only at hh
    rw [eq] at hh
    exact hh
  have H := gen (Fin 276) negGraph
  rw [negMult,negDegree,pow_one] at H
  have bad := H rfl negQ negFact
  rw [negCoeff] at bad
  omega

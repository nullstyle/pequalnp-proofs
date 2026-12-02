import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123883__k12

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start
theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)
theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩
def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token
def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask
def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words
def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank
def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))
def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws
def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length
theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp
theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp
theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩
def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j
theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask
def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b
theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]
section ScopeBase511
variable {mask : Nat} {target : Nat}
def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)
theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩
def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w
def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b
theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
def Masked (mask word : Nat) : Prop := word &&& mask = word
theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw
theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all
def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b
theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩
theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr
theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩
theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]
def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w
theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd
theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h
theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]
theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _
theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]
theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h
variable {rows : Nat}
def fullMask (rows : Nat) : Nat := 2 ^ rows - 1
theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl
theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩
theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))
abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m
def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m
theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]
theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]
theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..
theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]
theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp
theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]
theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]
theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]
def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))
theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]
def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn
theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]
theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat
def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val
theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]
theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))
theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]
theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]
theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq
theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i
theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3
theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all
def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)
theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩
namespace PackedRect
theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]
def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)
theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl
def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12
theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp
theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]
def full : ℕ := ((0xffffff <<< 60 ||| 0xfffffffffffffff) <<< 60 ||| 0xfffffffffffffff)
theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]
theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q
theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q
theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q
theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]
theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl
theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim
def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)
def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)
theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]
theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp
theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp
def rowM : ℕ := ((0x1001 <<< 60 ||| 0x1001001001001) <<< 60 ||| 0x1001001001001)
theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩
def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM
def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095
def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)
def hull (p : ℕ) : ℕ := hullC (Nat.land p full)
theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩
theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩
theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩
theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩
def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))
def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))
def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0
def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)
def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)
def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')
def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)
theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1
theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1
theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1
theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1
theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2
theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab
theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2
theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3
theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl
theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)
end PackedRect
def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0
def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows
theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]
def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val
def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)
theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)
theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩
theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩
theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b) % 12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw
def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word
theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl
def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws
theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢
theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail
theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same
theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)
def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]
theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]
theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩
theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m
theorem promiseWord {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hj
    · exact hp
  let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
  have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
  have hbank := hRaw u v
  have hfg := hGoal u v
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]
theorem promiseLower {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : Lower (fullMask (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := promiseWord raw goal A hRaw hGoal C hfan hrep
  have av : AvailableWord (fullMask (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega

end ScopeBase511

def lcGoal (n : Nat) : Nat := (1 <<< n) - 1
def lcMask (n : Nat) : Nat := (1 <<< (2*n)) - 1
def lcSep (n t a : Nat) : Nat :=
  if t = 0 then a &&& ((a >>> n) ^^^ lcGoal n) &&& lcGoal n
  else (a ^^^ (a >>> n)) &&& lcGoal n
def lcCov (n t : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => lcSep n t a ||| lcCov n t as
def lcFresh (n : Nat) (ws : List Nat) (z : Nat) : Bool :=
  z != 0 && z != lcMask n && !ws.contains z
def lcUnary (n : Nat) (ws : List Nat) (a : Nat) (check : List Nat → Bool) : Bool :=
  let z := a ^^^ lcMask n
  lcFresh n ws z && (check (z :: ws.erase a) || check (z :: ws))
def lcBin (n : Nat) (ws : List Nat) (a b z : Nat) (check : List Nat → Bool) : Bool :=
  lcFresh n ws z &&
    (let rs := (ws.erase a).erase b
     check (z :: rs) || check (z :: a :: rs) || check (z :: b :: rs) || check (z :: ws))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcGoal_bit (n i : Nat) : (lcGoal n).testBit i = decide (i < n) := by
  simp [lcGoal, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcMask_bit (n i : Nat) : (lcMask n).testBit i = decide (i < 2 * n) := by
  simp [lcMask, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcCov_bit (n t i : Nat) (ws : List Nat) :
    (lcCov n t ws).testBit i = true ↔ ∃ a ∈ ws, (lcSep n t a).testBit i = true := by
  induction ws with
  | nil => simp [lcCov]
  | cons a as ih =>
    simp [lcCov, Nat.testBit_or, ih]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcCov_live {n k t : Nat} {ws : List Nat}
    (live : LiveWord (lcMask n) (lcGoal n) k t ws.toFinset) :
    lcCov n t ws = lcGoal n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lcGoal_bit]
  by_cases hi : i < n
  · simp only [hi, decide_true]
    apply (lcCov_bit n t i ws).mpr
    have pos : (lcGoal n).testBit i = true := by simp [lcGoal_bit, hi]
    have neg : (lcGoal n).testBit (n + i) = false := by
      simp only [lcGoal_bit, decide_eq_false_iff_not]
      omega
    by_cases ht : t = 0
    · subst t
      obtain ⟨w, hw, pa, na⟩ := liveDirected live pos neg
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      simp [lcSep, lcGoal_bit, hi, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, pa, na]
    · have ma : AgreesAt i (n + i) (lcMask n) := by
        simp only [AgreesAt, lcMask_bit]
        have i1 : i < 2*n := by omega
        have i2 : n+i < 2*n := by omega
        simp [i1, i2]
      have sep : ∃ w ∈ ws.toFinset, ¬ AgreesAt i (n+i) w := by
        by_contra! none
        have ba := liveAgrees live ma none
        exact Bool.noConfusion (pos.symm.trans (ba.trans neg))
      obtain ⟨w, hw, diff⟩ := sep
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      unfold AgreesAt at diff
      simp only [lcSep, ht, ite_false, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
        lcGoal_bit, hi, decide_true, Bool.and_true]
      cases h : w.testBit i <;> cases g : w.testBit (n+i) <;> simp_all
  · simp only [hi, decide_false]
    cases hb : (lcCov n t ws).testBit i with
    | false => rfl
    | true =>
      obtain ⟨a, _, ha⟩ := (lcCov_bit n t i ws).mp hb
      by_cases ht : t = 0 <;> simp [lcSep, ht, Nat.testBit_and, lcGoal_bit, hi] at ha
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcFresh_of {n z : Nat} {ws : List Nat} (p : properWord (lcMask n) z) (h : z ∉ ws) :
    lcFresh n ws z = true := by
  simp [lcFresh, p.1, p.2, h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUnary_pos {n : Nat} {ws : List Nat} {a : Nat} {U : Finset Nat}
    {check : List Nat → Bool} (nd : ws.Nodup) (eq : ws.toFinset = insert a U)
    (fresh : lcFresh n ws (a ^^^ lcMask n) = true)
    (hz : a ^^^ lcMask n ∉ ws)
    (cont : ∀ v : List Nat, v.Nodup → v.toFinset = insert (a ^^^ lcMask n) U → check v = true) :
    lcUnary n ws a check = true := by
  let r := keepWord (decide (a ∈ U)) a ws
  have rs : r.toFinset = U := keepSet nd eq
  have nz : a ^^^ lcMask n ∉ r := fun h => hz (keepSubset _ _ _ _ h)
  have ok := cont ((a ^^^ lcMask n) :: r) (List.nodup_cons.mpr ⟨nz, keepNodup nd _ _⟩)
    (by simp [rs])
  by_cases h : a ∈ U <;> simp [lcUnary, fresh, r, keepWord, h] at ok ⊢ <;> simp [ok]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBin_pos {n : Nat} {ws : List Nat} {a b z : Nat} {U : Finset Nat}
    {check : List Nat → Bool} (nd : ws.Nodup) (_ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U))
    (fresh : lcFresh n ws z = true) (hz : z ∉ ws)
    (cont : ∀ v : List Nat, v.Nodup → v.toFinset = insert z U → check v = true) :
    lcBin n ws a b z check = true := by
  let r := (ws.erase a).erase b
  have rn : r.Nodup := (nd.erase a).erase b
  have ar : a ∉ r := fun h => (List.Nodup.not_mem_erase nd) (List.mem_of_mem_erase h)
  have br : b ∉ r := List.Nodup.not_mem_erase (nd.erase a)
  have zr : z ∉ r := fun h => hz (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  have za : z ≠ a := by
    intro h
    subst z
    exact hz (List.mem_toFinset.mp (by rw [eq]; simp))
  have zb : z ≠ b := by
    intro h
    subst z
    exact hz (List.mem_toFinset.mp (by rw [eq]; simp))
  have rs : r.toFinset = (U.erase a).erase b := by
    dsimp [r]
    rw [eraseWordSet (nd.erase a), eraseWordSet nd, eq]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert]
    tauto
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · have ok := cont (z :: ws) (List.nodup_cons.mpr ⟨hz, nd⟩) (by simp [eq, ha, hb])
    simp [lcBin, fresh, ok]
  · have ok := cont (z :: a :: r) (by simp [List.nodup_cons, za, zr, ar, rn]) (by
      simp only [List.toFinset_cons, rs]
      rw [Finset.erase_eq_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)), Finset.insert_erase ha])
    simp [lcBin, fresh, r] at ok ⊢
    simp [ok]
  · have ok := cont (z :: b :: r) (by simp [List.nodup_cons, zb, zr, br, rn]) (by
      simp [rs, Finset.erase_eq_of_notMem ha, Finset.insert_erase hb])
    simp [lcBin, fresh, r] at ok ⊢
    simp [ok]
  · have ok := cont (z :: r) (List.nodup_cons.mpr ⟨zr,rn⟩) (by
      simp [rs, Finset.erase_eq_of_notMem ha, Finset.erase_eq_of_notMem hb])
    simp [lcBin, fresh, r] at ok ⊢
    simp [ok]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBinary_moves {n : Nat} {ws : List Nat} {a b : Nat} {U : Finset Nat} {d : Bool}
    {check : List Nat → Bool} (nd : ws.Nodup) (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U))
    (p : properWord (lcMask n) (binWord d a b)) (newWord : binWord d a b ∉ ws.toFinset)
    (cont : ∀ v : List Nat, v.Nodup → v.toFinset = insert (binWord d a b) U → check v = true) :
    (ws.any fun x => ws.any fun y => decide (x < y) &&
      (lcBin n ws x y (x &&& y) check || lcBin n ws x y (x ||| y) check)) = true := by
  have one : ∀ (x y : Nat), x < y → ws.toFinset = insert x (insert y U) →
      binWord d x y = binWord d a b →
      (ws.any fun a => ws.any fun b => decide (a < b) &&
        (lcBin n ws a b (a &&& b) check || lcBin n ws a b (a ||| b) check)) = true := by
    intro x y hxy he hz
    have xm : x ∈ ws := List.mem_toFinset.mp (by rw [he]; simp)
    have ym : y ∈ ws := List.mem_toFinset.mp (by rw [he]; simp)
    apply List.any_eq_true.mpr
    refine ⟨x, xm, List.any_eq_true.mpr ⟨y, ym, ?_⟩⟩
    have fresh : binWord d x y ∉ ws := fun h => newWord (hz ▸ List.mem_toFinset.mpr h)
    have pf : properWord (lcMask n) (binWord d x y) := hz ▸ p
    have ok := lcBin_pos (check := check) nd (Nat.ne_of_lt hxy) he (lcFresh_of pf fresh)
      fresh (by simpa [hz] using cont)
    cases d <;> simp_all [binWord]
  rcases lt_or_gt_of_ne ab with lt | gt
  · exact one a b lt eq rfl
  · exact one b a gt (eq.trans (by rw [Finset.insert_comm])) (binWord_comm d b a)
def lcForce {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun q _ => cont (q+1)) word
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcForceEq {α : Type} (word : Nat) (cont : Nat → α) :
    lcForce word cont = cont word := by cases word <;> rfl
def lcFastUn (n t spare : Nat) (ws : List Nat) (a : Nat) (check : List Nat → Bool) : Bool :=
  lcForce (a ^^^ lcMask n) fun z =>
    lcFresh n ws z &&
      (z == lcGoal n ||
       (let rs := ws.erase a
        let full := lcGoal n
        let t' := t-1
        lcForce (lcCov n t' rs ||| lcSep n t' z) fun cover =>
          ((cover == full) && check (z :: rs)) ||
          ((decide (1 ≤ spare)) && ((cover ||| lcSep n t' a) == full) && check (z :: ws))))
def lcFastBin (n t spare : Nat) (ws rs : List Nat) (base a b z : Nat)
    (check : List Nat → Bool) : Bool :=
  lcForce z fun z =>
    lcFresh n ws z &&
     (z == lcGoal n ||
      lcForce (base ||| lcSep n t z) fun cover =>
       let full := lcGoal n
       ((cover == full) && check (z :: rs)) ||
       ((decide (1 ≤ spare)) &&
        ((((cover ||| lcSep n t a) == full) && check (z :: a :: rs)) ||
         (((cover ||| lcSep n t b) == full) && check (z :: b :: rs)))) ||
       ((decide (2 ≤ spare)) && check (z :: ws)))
def lcNegSep (n a : Nat) : Nat :=
  (a >>> n) &&& (lcGoal n ^^^ a) &&& lcGoal n
def lcUnate (n : Nat) (ws : List Nat) : Bool :=
  ws.all fun a =>
    let needed := lcCov n 1 (ws.erase a) ^^^ lcGoal n
    ((needed &&& lcSep n 0 a) == 0) || ((needed &&& lcNegSep n a) == 0)
def lcPolCover (mask goal : Nat) (S : Finset Nat) : Prop :=
  ∃ pol : Nat → Bool, ∀ i j : Nat, mask.testBit i = true → mask.testBit j = true →
    goal.testBit i = true → goal.testBit j = false →
    ∃ w ∈ S, w.testBit i = pol w ∧ w.testBit j = !(pol w)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcBinOrient (d sign : Bool) (a b i j : Nat)
    (hi : (binWord d a b).testBit i = sign) (hj : (binWord d a b).testBit j = !sign) :
    (a.testBit i = sign ∧ a.testBit j = !sign) ∨
    (b.testBit i = sign ∧ b.testBit j = !sign) := by
  cases d <;> cases sign <;> cases ai : a.testBit i <;> cases aj : a.testBit j <;>
    cases bi : b.testBit i <;> cases bj : b.testBit j <;>
    simp_all [binWord, Nat.testBit_and, Nat.testBit_or]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcFlipOrient {mask a i : Nat} {s : Bool} (hm : mask.testBit i = true)
    (h : (mask ^^^ a).testBit i = s) : a.testBit i = !s := by
  cases s <;> cases ha : a.testBit i <;> simp_all [Nat.testBit_xor]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUnateTight {mask goal k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) : S.card + t = k + 1 → lcPolCover mask goal S := by
  induction live using LiveWord.ind with
  | stop hp =>
    intro _
    exact ⟨fun _ => true, fun i j _ _ h1 h2 => ⟨goal, by simp, h1, h2⟩⟩
  | @unary k t U a ha fresh tail ih =>
    intro tight
    have vu : mask ^^^ a ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
    have sz := (liveWordSize tail).2
    rw [Finset.card_insert_of_notMem vu] at sz
    have au : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      omega
    rw [Finset.card_insert_of_notMem au] at tight
    obtain ⟨pol, covers⟩ := ih (by rw [Finset.card_insert_of_notMem vu]; omega)
    refine ⟨fun w => if w = a then !(pol (mask ^^^ a)) else pol w, ?_⟩
    intro i j mi mj gi gj
    obtain ⟨w, hw, hi, hj⟩ := covers i j mi mj gi gj
    rcases Finset.mem_insert.mp hw with rfl | hu
    · exact ⟨a, Finset.mem_insert_self a U, by simpa using lcFlipOrient mi hi,
        by simpa using lcFlipOrient mj hj⟩
    · have wa : w ≠ a := fun h => au (h ▸ hu)
      exact ⟨w, Finset.mem_insert_of_mem hu, by simpa [wa] using hi, by simpa [wa] using hj⟩
  | @binary k t U a b d ha hb hab fresh tail ih =>
    intro tight
    have vu : binWord d a b ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have sz := (liveWordSize tail).2
    rw [Finset.card_insert_of_notMem vu] at sz
    have au : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      have := Finset.card_insert_le b U
      omega
    have bu : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    have abu : a ∉ insert b U := by simp [hab, au]
    rw [Finset.card_insert_of_notMem abu, Finset.card_insert_of_notMem bu] at tight
    obtain ⟨pol, covers⟩ := ih (by rw [Finset.card_insert_of_notMem vu]; omega)
    refine ⟨fun w => if w = a ∨ w = b then pol (binWord d a b) else pol w, ?_⟩
    intro i j mi mj gi gj
    obtain ⟨w, hw, hi, hj⟩ := covers i j mi mj gi gj
    rcases Finset.mem_insert.mp hw with rfl | hu
    · rcases lcBinOrient d _ a b i j hi hj with ⟨ai, aj⟩ | ⟨bi, bj⟩
      · exact ⟨a, by simp, by simpa using ai, by simpa using aj⟩
      · exact ⟨b, by simp, by simpa using bi, by simpa using bj⟩
    · have wa : w ≠ a := fun h => au (h ▸ hu)
      have wb : w ≠ b := fun h => bu (h ▸ hu)
      exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),
        by simpa [wa, wb] using hi, by simpa [wa, wb] using hj⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcTightOne {n : Nat} {ws : List Nat} {pol : Nat → Bool}
    (covers : ∀ i j : Nat, (lcMask n).testBit i = true → (lcMask n).testBit j = true →
      (lcGoal n).testBit i = true → (lcGoal n).testBit j = false →
      ∃ w ∈ ws.toFinset, w.testBit i = pol w ∧ w.testBit j = !(pol w))
    {a i : Nat} (hi : i < n) (other : (lcCov n 1 (ws.erase a)).testBit i = false) :
    a.testBit i = pol a ∧ a.testBit (n+i) = !(pol a) := by
  have pi : i < 2*n := by omega
  have pj : n+i < 2*n := by omega
  have gj : ¬ n+i < n := by omega
  obtain ⟨w, hw, wp, wn⟩ := covers i (n+i) (by simp [lcMask_bit, pi])
    (by simp [lcMask_bit, pj]) (by simp [lcGoal_bit, hi]) (by simp [lcGoal_bit, gj])
  by_cases wa : w = a
  · exact wa ▸ And.intro wp wn
  · have mem : w ∈ ws.erase a := (List.mem_erase_of_ne wa).mpr (List.mem_toFinset.mp hw)
    have sep : (lcSep n 1 w).testBit i = true := by
      cases hp : pol w <;>
        simp [lcSep, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor, lcGoal_bit, hi, wp, wn, hp]
    have cv := (lcCov_bit n 1 i (ws.erase a)).mpr ⟨w, mem, sep⟩
    simp [other] at cv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUnateSound {n k t : Nat} {ws : List Nat} (nd : ws.Nodup)
    (live : LiveWord (lcMask n) (lcGoal n) k t ws.toFinset)
    (tight : ws.length + t = k + 1) : lcUnate n ws = true := by
  obtain ⟨pol, covers⟩ := lcUnateTight live (by simpa [List.toFinset_card_of_nodup nd] using tight)
  unfold lcUnate
  apply List.all_eq_true.mpr
  intro a ha
  let cv := lcCov n 1 (ws.erase a)
  change ((cv ^^^ lcGoal n) &&& lcSep n 0 a == 0 || (cv ^^^ lcGoal n) &&& lcNegSep n a == 0) = true
  cases pa : pol a with
  | false =>
    have eq : (cv ^^^ lcGoal n) &&& lcSep n 0 a = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n
      · cases hcv : cv.testBit i with
        | true => simp [Nat.testBit_and, Nat.testBit_xor, lcGoal_bit, hi, hcv]
        | false =>
          have ⟨ai, aj⟩ := lcTightOne covers hi (show (lcCov n 1 (ws.erase a)).testBit i = false from hcv)
          simp [lcSep, Nat.testBit_and, ai, pa]
      · simp [lcSep, Nat.testBit_and, lcGoal_bit, hi]
    simp [eq]
  | true =>
    have eq : (cv ^^^ lcGoal n) &&& lcNegSep n a = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n
      · cases hcv : cv.testBit i with
        | true => simp [Nat.testBit_and, Nat.testBit_xor, lcGoal_bit, hi, hcv]
        | false =>
          have ⟨ai, aj⟩ := lcTightOne covers hi (show (lcCov n 1 (ws.erase a)).testBit i = false from hcv)
          simp [lcNegSep, Nat.testBit_and, Nat.testBit_shiftRight, aj, pa]
      · simp [lcNegSep, Nat.testBit_and, lcGoal_bit, hi]
    simp [eq]

namespace CutFast
def lcUSearch (n : Nat) (permit : List (List Nat) → Nat → Nat → List Nat → Bool) : Nat → Nat → List (List Nat) → List Nat → Bool
  | 0, _, _, ws => ws.contains (lcGoal n)
  | k + 1, t, ctx, ws =>
    permit ctx (k+1) t ws && (ws.contains (lcGoal n) ||
      (decide (ws.length + t ≤ k + 2) && decide (t ≤ k + 1) &&
       (lcCov n t ws == lcGoal n) &&
       (decide (t = 0 ∨ ws.length+t ≠ k+2) || lcUnate n ws) &&
       ((decide (0 < t) && ws.any (fun a => lcUnary n ws a (lcUSearch n permit k (t-1) (ws :: ctx)))) ||
        ws.any (fun a => ws.any (fun b =>
          decide (a < b) &&
           (lcBin n ws a b (a &&& b) (lcUSearch n permit k t (ws :: ctx)) ||
            lcBin n ws a b (a ||| b) (lcUSearch n permit k t (ws :: ctx))))))))
def lcUFast (n : Nat) (permit : List (List Nat) → Nat → Nat → List Nat → Bool) : Nat → Nat → List (List Nat) → List Nat → Bool
  | 0, _, _, ws => ws.contains (lcGoal n)
  | k+1, t, ctx, ws =>
    ws.contains (lcGoal n) ||
    (decide (ws.length+t ≤ k+2) && decide (t ≤ k+1) && (lcCov n t ws == lcGoal n) &&
     (decide (t = 0 ∨ ws.length+t ≠ k+2) || lcUnate n ws) && permit ctx (k+1) t ws &&
     (let spare := k+2-(ws.length+t)
      ((decide (0 < t) && ws.any (fun a => lcFastUn n t spare ws a (lcUFast n permit k (t-1) (ws :: ctx)))) ||
       ws.any (fun a => ws.any (fun b =>
        decide (a<b) &&
          (let rs := (ws.erase a).erase b
           lcForce (lcCov n t rs) fun base =>
            lcFastBin n t spare ws rs base a b (a &&& b) (lcUFast n permit k t (ws :: ctx)) ||
            lcFastBin n t spare ws rs base a b (a ||| b) (lcUFast n permit k t (ws :: ctx))))))))
section
variable {permit : List (List Nat) → Nat → Nat → List Nat → Bool}
theorem lcUSearchSound {n fuel k t : Nat}
    (pass : ∀ (ctx : List (List Nat)) {fuel k t : Nat} {ws : List Nat}, ws.Nodup →
      LiveWord (lcMask n) (lcGoal n) k t ws.toFinset → k ≤ fuel → permit ctx fuel t ws = true)
    (ctx : List (List Nat)) {ws : List Nat} (nd : ws.Nodup)
    (live : LiveWord (lcMask n) (lcGoal n) k t ws.toFinset) (cap : k ≤ fuel) :
    lcUSearch n permit fuel t ctx ws = true := by
  induction fuel generalizing k t ws ctx with
  | zero =>
    have eqk : k = 0 := by omega
    subst k
    obtain ⟨_, h, _⟩ := live
    have member : lcGoal n ∈ ws := List.mem_toFinset.mp (by rw [h]; simp)
    simp [lcUSearch, member]
  | succ fuel ih =>
    rw [lcUSearch,pass ctx nd live cap,Bool.true_and]
    by_cases fin : lcGoal n ∈ ws
    · simp [fin]
    have size := liveWordSize live
    have card : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    have len : ws.length + t ≤ fuel + 2 := by omega
    have nt : t ≤ fuel + 1 := by omega
    have cv := lcCov_live live
    have un : (decide (t = 0 ∨ ws.length+t ≠ fuel+2) || lcUnate n ws) = true := by
      by_cases tight : ws.length+t = fuel+2
      · have eqk : k = fuel+1 := by omega
        simp [lcUnateSound nd live (by omega)]
      · simp [tight]
    have absent : ws.contains (lcGoal n) = false := by simpa using fin
    simp only [absent, Bool.false_or, len, nt, decide_true,
      cv, beq_self_eq_true, un, Bool.true_and]
    cases k with
    | zero =>
      obtain ⟨_, h, _⟩ := live
      exact (fin (List.mem_toFinset.mp (by rw [h]; simp))).elim
    | succ k =>
      rcases live with ⟨u,U,a,rt,eq,_,fresh,tail⟩ | ⟨U,a,b,d,eq,_,_,ab,fresh,tail⟩
      · subst t
        have member : a ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
        have newWord : a ^^^ lcMask n ∉ ws := by
          intro h
          apply fresh
          rw [← eq, Nat.xor_comm]
          exact List.mem_toFinset.mpr h
        have proper : properWord (lcMask n) (a ^^^ lcMask n) := by
          rw [Nat.xor_comm]
          exact liveWordProper tail _ (Finset.mem_insert_self ..)
        have ok := lcUnary_pos (n := n) (ws := ws) (check := lcUSearch n permit fuel (u+1-1) (ws::ctx))
          nd eq (lcFresh_of proper newWord) newWord (by
            intro v vn ve
            apply ih (ws::ctx) vn (k := k) _ (by omega)
            simpa [ve, Nat.xor_comm a (lcMask n)] using tail)
        have ex : (ws.any fun a => lcUnary n ws a (lcUSearch n permit fuel (u+1-1) (ws::ctx))) = true :=
          List.any_eq_true.mpr ⟨a, member, ok⟩
        rw [ex]
        simp
      · have p := liveWordProper tail _ (Finset.mem_insert_self ..)
        have fm : binWord d a b ∉ ws.toFinset := eq ▸ fresh
        have ok := lcBinary_moves (check := lcUSearch n permit fuel t (ws::ctx)) nd ab eq p fm (by
          intro v vn ve
          apply ih (ws::ctx) vn (k := k) _ (by omega)
          simpa [ve] using tail)
        simp [ok]
private theorem lcUDemand {ctx} {n k t : Nat} {ws : List Nat} (hs : lcUSearch n permit k t ctx ws = true)
    (no : lcGoal n ∉ ws) : ws.length+t ≤ k+1 ∧ lcCov n t ws = lcGoal n := by
  cases k with
  | zero => simp [lcUSearch, no] at hs
  | succ k =>
    simp only [lcUSearch, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hs
    rcases hs.2 with goal | ⟨⟨⟨⟨size, ht⟩, cov⟩, _⟩, _⟩
    · contradiction
    · exact ⟨size, cov⟩
private theorem lcUCovErase {n t a : Nat} {ws : List Nat} (mem : a ∈ ws) :
    lcCov n t ws = lcSep n t a ||| lcCov n t (ws.erase a) := by
  induction ws with
  | nil => simp at mem
  | cons x xs ih =>
    by_cases e : x = a
    · subst x; simp [lcCov]
    · have am : a ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      simp [lcCov, List.erase_cons_tail, e, ih am, Nat.or_left_comm, Nat.or_assoc, Nat.or_comm]
private theorem lcUAbsentCons {x z : Nat} {ws : List Nat} (h : x ≠ z ∧ x ∉ ws) : x ∉ z :: ws := by
  simpa only [List.mem_cons, not_or] using h
private theorem lcUFastUnSound {ctx} {n k t a : Nat} {ws : List Nat} (am : a ∈ ws)
    (no : lcGoal n ∉ ws) (ht : 0 < t)
    (ih : ∀ {t : Nat} {s : List Nat}, lcUSearch n permit k t ctx s = true → lcUFast n permit k t ctx s = true)
    (hs : lcUnary n ws a (lcUSearch n permit k (t-1) ctx) = true) :
    lcFastUn n t (k+2-(ws.length+t)) ws a (lcUFast n permit k (t-1) ctx) = true := by
  let z := a ^^^ lcMask n
  change (lcFresh n ws z && (lcUSearch n permit k (t-1) ctx (z :: ws.erase a) || lcUSearch n permit k (t-1) ctx (z :: ws))) = true at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
  obtain ⟨fresh, move⟩ := hs
  simp only [lcFastUn, lcForceEq, ← show z = a ^^^ lcMask n from rfl, fresh, Bool.true_and,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases eq : z = lcGoal n
  · exact Or.inl eq
  right
  have noZ := Ne.symm eq
  have noR : lcGoal n ∉ ws.erase a := fun h => no (List.mem_of_mem_erase h)
  rcases move with drop | keep
  · left
    obtain ⟨_, cov⟩ := lcUDemand drop (by apply lcUAbsentCons; exact ⟨noZ,noR⟩)
    exact ⟨(Nat.or_comm ..).trans cov, ih drop⟩
  · right
    obtain ⟨size,cov⟩ := lcUDemand keep (by apply lcUAbsentCons; exact ⟨noZ,no⟩)
    simp only [List.length_cons] at size
    refine ⟨⟨by omega, ?_⟩, ih keep⟩
    rw [lcCov, lcUCovErase am] at cov
    simpa only [Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov
private theorem lcUFastBinSound {ctx} {n k t a b z : Nat} {ws : List Nat} (am : a ∈ ws) (bm : b ∈ ws)
    (ab : a < b) (no : lcGoal n ∉ ws)
    (ih : ∀ {t : Nat} {s : List Nat}, lcUSearch n permit k t ctx s = true → lcUFast n permit k t ctx s = true)
    (hs : lcBin n ws a b z (lcUSearch n permit k t ctx) = true) :
    lcFastBin n t (k+2-(ws.length+t)) ws ((ws.erase a).erase b)
      (lcCov n t ((ws.erase a).erase b)) a b z (lcUFast n permit k t ctx) = true := by
  let rs := (ws.erase a).erase b
  change (lcFresh n ws z && (lcUSearch n permit k t ctx (z::rs) || lcUSearch n permit k t ctx (z::a::rs) ||
    lcUSearch n permit k t ctx (z::b::rs) || lcUSearch n permit k t ctx (z::ws))) = true at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
  obtain ⟨fresh, move⟩ := hs
  simp only [lcFastBin, lcForceEq, fresh, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  by_cases eq : z = lcGoal n
  · exact Or.inl eq
  right
  have noZ := Ne.symm eq
  have noR : lcGoal n ∉ rs := fun h => no (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  have br := (List.mem_erase_of_ne (Nat.ne_of_gt ab)).mpr bm
  have al := List.length_erase_of_mem am
  have bl : rs.length = (ws.erase a).length-1 := List.length_erase_of_mem br
  rcases move with ((drop | keepA) | keepB) | both
  · left; left
    obtain ⟨_, cov⟩ := lcUDemand drop (lcUAbsentCons ⟨noZ,noR⟩)
    exact ⟨(Nat.or_comm ..).trans cov, ih drop⟩
  · left; right
    have noA : lcGoal n ≠ a := fun e => no (e ▸ am)
    obtain ⟨size,cov⟩ := lcUDemand keepA (lcUAbsentCons ⟨noZ,lcUAbsentCons ⟨noA,noR⟩⟩)
    simp only [List.length_cons] at size
    refine ⟨by omega, Or.inl ⟨?_, ih keepA⟩⟩
    simpa only [lcCov, rs, Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov
  · left; right
    have noB : lcGoal n ≠ b := fun e => no (e ▸ bm)
    obtain ⟨size,cov⟩ := lcUDemand keepB (lcUAbsentCons ⟨noZ,lcUAbsentCons ⟨noB,noR⟩⟩)
    simp only [List.length_cons] at size
    refine ⟨by omega, Or.inr ⟨?_, ih keepB⟩⟩
    simpa only [lcCov, rs, Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov
  · right
    obtain ⟨size,_⟩ := lcUDemand both (lcUAbsentCons ⟨noZ,no⟩)
    simp only [List.length_cons] at size
    exact ⟨by omega, ih both⟩
theorem lcUSearchToUFast {ctx} {n k t : Nat} {ws : List Nat} (h : lcUSearch n permit k t ctx ws = true) :
    lcUFast n permit k t ctx ws = true := by
  induction k generalizing t ws ctx with
  | zero => exact h
  | succ k ih =>
    simp only [lcUSearch, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    simp only [lcUFast, lcForceEq, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
      List.any_eq_true, decide_eq_true_eq, beq_iff_eq]
    by_cases hit : lcGoal n ∈ ws
    · exact Or.inl hit
    obtain ⟨pre, (⟨ht,a,am,un⟩ | ⟨a,am,b,bm,ab,bin⟩)⟩ := h.2.resolve_left hit
    · exact Or.inr ⟨⟨pre,h.1⟩, Or.inl ⟨ht,a,am,lcUFastUnSound am hit ht (fun h => ih h) un⟩⟩
    · refine Or.inr ⟨⟨pre,h.1⟩, Or.inr ⟨a,am,b,bm,ab,?_⟩⟩
      exact bin.imp (lcUFastBinSound am bm ab hit (fun h => ih h)) (lcUFastBinSound am bm ab hit (fun h => ih h))
end
theorem rawBoundTokens {mask goal fuel : Nat} {roots : List Nat}
    (masked : ∀ w ∈ roots, Masked mask w) (proper : properWord mask goal)
    (nd : roots.Nodup)
    (closed : ∀ (t i : Nat), t ≤ fuel → i < 2^roots.length →
      ∀ k ≤ fuel, ¬LiveWord mask goal k t (rootWords roots i).toFinset) :
    Lower mask roots goal (fuel+1) := by
  intro values built found
  by_contra! short
  obtain ⟨k,t,S,depth,live,pins⟩ := extractWordLive masked built found proper
  obtain ⟨i,hi,eq⟩ := rootToken roots S
  have sub : S ⊆ roots.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (pins x hx)
  rw [Finset.inter_eq_right.mpr sub] at eq
  have sz := (liveWordSize live).1
  exact closed t i (by omega) hi k (by omega) (eq.symm ▸ live)
end CutFast

def full123883Bank : List Nat := [((((((((((0x7 <<< 60) ||| 0x7007007007007) <<< 60) ||| 0x7007007007007) <<< 60) ||| 0x7007000000000) <<< 60) ||| 0x0) <<< 60) ||| 0xffffff),((((((((((0x18 <<< 60) ||| 0x18018018018018) <<< 60) ||| 0x18018018018018) <<< 60) ||| 0x18018000000000) <<< 60) ||| 0x0) <<< 60) ||| 0xfffffffff000000),((((((((((0xe0 <<< 60) ||| 0xe00e00e00e00e0) <<< 60) ||| 0xe00e00e00e00e0) <<< 60) ||| 0xe00e0000000000) <<< 60) ||| 0xffffff) <<< 60) ||| 0x0),((((((((((0x700 <<< 60) ||| 0x700700700700700) <<< 60) ||| 0x700700700700700) <<< 60) ||| 0x700700000000000) <<< 60) ||| 0xffffff000000) <<< 60) ||| 0x0),((((((((((0x800 <<< 60) ||| 0x800800800800800) <<< 60) ||| 0x800800800800800) <<< 60) ||| 0x800800fffffffff) <<< 60) ||| 0xfff000000000000) <<< 60) ||| 0x0),((((((((((0x100 <<< 60) ||| 0x100100100100100) <<< 60) ||| 0x100100100100100) <<< 60) ||| 0x100100000000000) <<< 60) ||| 0xfff000000000fff) <<< 60) ||| 0xfff000fff),((((((((((0x20 <<< 60) ||| 0x20020020020020) <<< 60) ||| 0x20020020020020) <<< 60) ||| 0x20020000000fff) <<< 60) ||| 0xfff000000) <<< 60) ||| 0xfff000fff000),((((((((((0x241 <<< 60) ||| 0x241241241241241) <<< 60) ||| 0x241241241241241) <<< 60) ||| 0x241241000fff000) <<< 60) ||| 0x0) <<< 60) ||| 0xfff000000000000),((((((((((0xa <<< 60) ||| 0xa00a00a00a00a) <<< 60) ||| 0xa00a00a00a00a) <<< 60) ||| 0xa00afff000000) <<< 60) ||| 0xfff000fff000) <<< 60) ||| 0x0),((((((((((0xc94 <<< 60) ||| 0xc94c94c94c94c94) <<< 60) ||| 0xc94c94c94c94c94) <<< 60) ||| 0xc94c94000000000) <<< 60) ||| 0x0) <<< 60) ||| 0x0)]
def full123883ToRaw (i : Fin 313) : Fin 313 := Fin.ofNat _ (([0,12,156,157,158,24,36,48,159,160,60,161,162,72,163,164,84,165,96,166,108,120,132,144,167] : List Nat).getD i.val 312)
def full123883ToPack (i : Fin 313) : Fin 313 := Fin.ofNat _ (([0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,5,5,5,5,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,10,10,10,10,10,10,10,10,10,10,10,10,13,13,13,13,13,13,13,13,13,13,13,13,16,16,16,16,16,16,16,16,16,16,16,16,18,18,18,18,18,18,18,18,18,18,18,18,20,20,20,20,20,20,20,20,20,20,20,20,21,21,21,21,21,21,21,21,21,21,21,21,22,22,22,22,22,22,22,22,22,22,22,22,23,23,23,23,23,23,23,23,23,23,23,23,2,3,4,8,9,11,12,14,15,17,19,24,2,3,4,8,9,11,12,14,15,17,19,24,2,3,4,8,9,11,12,14,15,17,19,24,2,3,4,8,9,11,12,14,15,17,19,24,2,3,4,8,9,11,12,14,15,17,19,24,2,3,4,8,9,11,12,14,15,17,19,24,2,3,4,8,9,11,12,14,15,17,19,24,2,3,4,8,9,11,12,14,15,17,19,24,2,3,4,8,9,11,12,14,15,17,19,24,2,3,4,8,9,11,12,14,15,17,19,24,2,3,4,8,9,11,12,14,15,17,19,24,2,3,4,8,9,11,12,14,15,17,19,24,2,3,4,8,9,11,12,14,15,17,19,24] : List Nat).getD i.val 25)

def signedStocks : List Nat := [495, 503, 507, 509, 510, 511, 751, 759, 763, 765, 766, 767, 879, 887, 891, 893, 894, 895, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 1007, 1015, 1019, 1021, 1022, 1023]
def hasCover (i : Nat) := signedStocks.contains i || (lcCov 156 1 (rootWords full123883Bank i) != lcGoal 156)
theorem splitCover (a n : Nat) (l : treeBlock a (n/2) hasCover = true)
    (r : treeBlock (a+n/2) (n-n/2) hasCover = true) : treeBlock a n hasCover=true := by
  have h := @treeBlock_merge a (n/2) (n-n/2) hasCover l r
  rwa [Nat.add_sub_of_le (Nat.div_le_self ..)] at h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem signedStocksCheck : treeBlock 0 1024 hasCover = true := by
  iterate 4 (all_goals apply splitCover)
  all_goals as_aux_lemma => decide +kernel
theorem stockOfLive {k t i : Nat} (hi : i<1024) (pos : t≠0)
    (live : LiveWord (lcMask 156) (lcGoal 156) k t (rootWords full123883Bank i).toFinset) :
    i ∈ signedStocks := by
  have cov := lcCov_live live
  have same (ws : List Nat) : lcCov 156 1 ws = lcCov 156 t ws := by
    induction ws with
    | nil => rfl
    | cons a ws ih => simp only [lcCov,lcSep,show ¬(1=0) by decide,pos,ite_false,ih]
  have val := treeBlock_at signedStocksCheck (i:=i) (Nat.zero_le _) hi
  simpa only [hasCover,same,cov,bne_self_eq_false,Bool.or_false,List.contains_iff_mem] using val

namespace CutFast
theorem liveReindex {mask goal : Nat} (select : Fin rows → Fin rows)
    (inj : ∀ {a b : Nat}, Masked mask a → Masked mask b → relabel select a = relabel select b → a = b)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord (relabel select mask) (relabel select goal) k t (S.image (relabel select)) := by
  let f := relabel select
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord (f mask) (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) eq)⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton]
    exact LiveWord.stop (proper (masked goal (Finset.mem_singleton_self _)) hp)
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = f mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      exact relabelXor ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord (f mask) (f goal) (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord (f mask) (f goal) k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord (f mask) (f goal) (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord (f mask) (f goal) k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht
theorem reindexInj {q d : Nat} (select inverse : Fin d → Fin d)
    (hd : q ≤ d)
    (left : ∀ i : Fin q, (select (inverse ⟨i.val, by omega⟩)).val = i.val)
    {a b : Nat} (ma : Masked (fullMask q) a) (mb : Masked (fullMask q) b)
    (eq : relabel select a = relabel select b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < q
  · let x : Fin q := ⟨i,hi⟩
    have h := congrArg (fun w : Nat => w.testBit (inverse ⟨i,by omega⟩).val) eq
    simp only [relabelBit] at h
    have coord : (select (inverse ⟨i,by omega⟩)).val = i := left x
    simpa only [coord] using h
  · have hm : (fullMask q).testBit i = false := by simp [fullMask,Nat.testBit_two_pow_sub_one,hi]
    have van {w : Nat} (mw : Masked (fullMask q) w) : w.testBit i = false := by
      have h := congrArg (fun x : Nat => x.testBit i) mw
      simpa only [Nat.testBit_and,hm,Bool.and_false] using h.symm
    rw [van ma,van mb]
theorem rootMap (roots : List Nat) (f : Nat → Nat) (i : Nat) :
    (rootWords (roots.map f) i).toFinset = (rootWords roots i).toFinset.image f := by
  induction roots generalizing i with
  | nil => simp [rootWords]
  | cons a xs ih =>
    simp only [List.map_cons]
    change (if i &&& 1 == 0 then rootWords (xs.map f) (i >>> 1)
      else f a :: rootWords (xs.map f) (i >>> 1)).toFinset = _
    change _ = (if i &&& 1 == 0 then rootWords xs (i >>> 1) else a :: rootWords xs (i >>> 1)).toFinset.image f
    split <;> simp [ih]
end CutFast

def full123883Raw : List Nat := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]

def flipCell (x : Fin 25) : Fin 25 := Fin.ofNat _ (([1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 16, 15, 17, 18, 19, 11, 10, 12, 13, 14, 21, 20, 22, 23, 24] : List Nat).getD x.val 0)
theorem flipRaw {i j k t : Nat}
    (same : (rootWords full123883Raw i).toFinset.image (relabel flipCell) = (rootWords full123883Raw j).toFinset)
    (live : LiveWord 33554431 16065763 k t (rootWords full123883Raw i).toFinset) :
    LiveWord 33554431 16065763 k t (rootWords full123883Raw j).toFinset := by
  have masked : ∀ w ∈ full123883Raw, Masked (fullMask 25) w := stockMaskedOfCheck (by decide +kernel)
  have h := CutFast.liveReindex flipCell (mask:=fullMask 25)
    (CutFast.reindexInj flipCell flipCell (q:=25) (by decide) (by decide +kernel))
    live (fun w hw => masked w ((rootWordSublist full123883Raw i).subset (List.mem_toFinset.mp hw)))
  have m : relabel flipCell (fullMask 25) = 33554431 := by decide +kernel
  have g : relabel flipCell 16065763 = 16065763 := by decide +kernel
  simpa only [m,g,same] using h

namespace Grade
def build (m g : Nat) : Nat → Nat → Finset Nat → Prop
  | 0, _, s => g ∈ s
  | k+1, t, s => build m g k t s ∨
    (0<t ∧ ∃ a∈s, build m g k (t-1) (insert (m ^^^ a) s)) ∨
    (∃ a∈s, ∃ b∈s, ∃ d, build m g k t (insert (binWord d a b) s))
theorem monotone {m g n t v : Nat} {s q : Finset Nat} (sub : s⊆q) (lt : t≤v)
    (h : build m g n t s) : build m g n v q := by
  induction n generalizing t v s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h|⟨pos,a,ha,h⟩|⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub lt h)
    · exact Or.inr (Or.inl ⟨by omega,a,sub ha,ih (Finset.insert_subset_insert _ sub) (by omega) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) lt h⟩)
theorem projected {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ build m (goal &&& m) n t (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,monotone ?_ (by omega) built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨by omega,_,old,monotone ?_ (by omega) built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,monotone ?_ (by omega) built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,monotone ?_ (by omega) built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto
theorem compress {m g k t S} (pg : properWord m g) (masked : ∀ a∈S, Masked m a)
    (h : build m g k t S) : ∃ j ≤ k, ∃ v ≤ t, ∃ u ⊆ S, LiveWord m g j v u := by
  induction k generalizing S t with
  | zero => exact ⟨0,le_rfl,0,Nat.zero_le _,{g},Finset.singleton_subset_iff.mpr h,.stop pg⟩
  | succ k ih =>
    rcases h with h | ⟨pt,a,ha,tail⟩ | ⟨a,ha,b,hb,d,tail⟩
    · obtain ⟨j,hj,vv,hv,u,hu,run⟩ := ih masked h
      exact ⟨j,by omega,vv,hv,u,hu,run⟩
    · let v := m ^^^ a
      have ma := masked a ha
      have eqA : a &&& m = a := ma
      have mv : Masked m v := by
        change (m ^^^ a) &&& m = m ^^^ a
        rw [cofNot (mask:=m) (m:=m) (Nat.and_self _),eqA]
      obtain ⟨j,hj,vv,hv,u,hu,run⟩ := ih (S := insert v S) (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact mv
        · exact masked x hx) tail
      by_cases ss : u ⊆ S
      · exact ⟨j,by omega,vv,by omega,u,ss,run⟩
      have vu : v ∈ u := by
        by_contra hv
        exact ss (fun x hx => (Finset.mem_insert.mp (hu hx)).resolve_left (fun eq => hv (eq ▸ hx)))
      have vs : v ∉ S := fun hv => ss ((Finset.insert_eq_of_mem hv) ▸ hu)
      have pv := liveWordProper run v vu
      have pa : properWord m a := by
        constructor
        · rintro rfl
          exact pv.2 (by simp [v])
        · rintro rfl
          exact pv.1 (by simp [v])
      let tailStock := u.erase v
      have sub : tailStock ⊆ S := by
        intro x hx
        have e := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (hu e.2)).resolve_left e.1
      have rt : LiveWord m g j vv (insert v tailStock) := by
        rwa [show insert v tailStock = u from Finset.insert_erase vu]
      have big : insert a tailStock ⊆ S := Finset.insert_subset ha sub
      exact ⟨j+1,by omega,vv+1,by omega,_,big,LiveWord.unary pa (fun hx => vs (big hx)) rt⟩
    let v := binWord d a b
    have ma := masked a ha
    have mb := masked b hb
    change a &&& m = a at ma
    change b &&& m = b at mb
    have mv : Masked m v := by
      change binWord d a b &&& m = _
      rw [cofBinary,ma,mb]
    obtain ⟨j,hj,vv,hv,u,hu,run⟩ := ih (S := insert v S) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact mv
      · exact masked x hx) tail
    by_cases ss : u ⊆ S
    · exact ⟨j,by omega,vv,by omega,u,ss,run⟩
    have vu : v ∈ u := by
      by_contra hv
      exact ss (fun x hx => (Finset.mem_insert.mp (hu hx)).resolve_left (fun eq => hv (eq ▸ hx)))
    have vs : v ∉ S := fun hv => ss ((Finset.insert_eq_of_mem hv) ▸ hu)
    have pv := liveWordProper run v vu
    have dif : a ≠ b := by
      rintro rfl
      apply vs
      simpa [v,binWord] using (show (if d then a else a) ∈ S by simpa)
    have flat : ¬(maskedFlat m a ∨ maskedFlat m b) := by
      intro hh
      have eq := simpleBin (d := d) hh
      change v &&& m = 0 ∨ v &&& m = m ∨ v &&& m = a &&& m ∨ v &&& m = b &&& m at eq
      rw [mv,ma,mb] at eq
      rcases eq with eq|eq|eq|eq
      · exact pv.1 eq
      · exact pv.2 eq
      · exact vs (eq ▸ ha)
      · exact vs (eq ▸ hb)
    have pa : properWord m a := by
      have : ¬ maskedFlat m a := fun f => flat (Or.inl f)
      simpa [properWord,maskedFlat,ma,not_or] using this
    have pb : properWord m b := by
      have : ¬ maskedFlat m b := fun f => flat (Or.inr f)
      simpa [properWord,maskedFlat,mb,not_or] using this
    let tailStock := u.erase v
    have sub : tailStock ⊆ S := by
      intro x hx
      have e := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (hu e.2)).resolve_left e.1
    have rt : LiveWord m g j vv (insert v tailStock) := by
      rwa [show insert v tailStock = u from Finset.insert_erase vu]
    have big : insert a (insert b tailStock) ⊆ S := Finset.insert_subset ha (Finset.insert_subset hb sub)
    exact ⟨j+1,by omega,vv,hv,_,big,LiveWord.binary pa pb dif (fun hx => vs (big hx)) rt⟩
end Grade

def lcUSearch (n : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, ws => ws.contains (lcGoal n)
  | k + 1, t, ws =>
    ws.contains (lcGoal n) ||
      (decide (ws.length + t ≤ k + 2) && decide (t ≤ k + 1) &&
       (lcCov n t ws == lcGoal n) &&
       (decide (t = 0 ∨ ws.length+t ≠ k+2) || lcUnate n ws) &&
       ((decide (0 < t) && ws.any (fun a => lcUnary n ws a (lcUSearch n k (t-1)))) ||
        ws.any (fun a => ws.any (fun b =>
          decide (a < b) &&
           (lcBin n ws a b (a &&& b) (lcUSearch n k t) ||
            lcBin n ws a b (a ||| b) (lcUSearch n k t))))))
def lcUFast (n : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, ws => ws.contains (lcGoal n)
  | k+1, t, ws =>
    ws.contains (lcGoal n) ||
    (decide (ws.length+t ≤ k+2) && decide (t ≤ k+1) && (lcCov n t ws == lcGoal n) &&
     (decide (t = 0 ∨ ws.length+t ≠ k+2) || lcUnate n ws) &&
     (let spare := k+2-(ws.length+t)
      ((decide (0 < t) && ws.any (fun a => lcFastUn n t spare ws a (lcUFast n k (t-1)))) ||
       ws.any (fun a => ws.any (fun b =>
        decide (a<b) &&
          (let rs := (ws.erase a).erase b
           lcForce (lcCov n t rs) fun base =>
            lcFastBin n t spare ws rs base a b (a &&& b) (lcUFast n k t) ||
            lcFastBin n t spare ws rs base a b (a ||| b) (lcUFast n k t)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUSearchSound {n fuel k t : Nat} {ws : List Nat} (nd : ws.Nodup)
    (live : LiveWord (lcMask n) (lcGoal n) k t ws.toFinset) (cap : k ≤ fuel) :
    lcUSearch n fuel t ws = true := by
  induction fuel generalizing k t ws with
  | zero =>
    have eqk : k = 0 := by omega
    subst k
    obtain ⟨_, h, _⟩ := live
    have member : lcGoal n ∈ ws := List.mem_toFinset.mp (by rw [h]; simp)
    simp [lcUSearch, member]
  | succ fuel ih =>
    rw [lcUSearch]
    by_cases fin : lcGoal n ∈ ws
    · simp [fin]
    have size := liveWordSize live
    have card : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    have len : ws.length + t ≤ fuel + 2 := by omega
    have nt : t ≤ fuel + 1 := by omega
    have cv := lcCov_live live
    have un : (decide (t = 0 ∨ ws.length+t ≠ fuel+2) || lcUnate n ws) = true := by
      by_cases tight : ws.length+t = fuel+2
      · have eqk : k = fuel+1 := by omega
        simp [lcUnateSound nd live (by omega)]
      · simp [tight]
    have absent : ws.contains (lcGoal n) = false := by simpa using fin
    simp only [absent, Bool.false_or, len, nt, decide_true,
      cv, beq_self_eq_true, un, Bool.true_and]
    cases k with
    | zero =>
      obtain ⟨_, h, _⟩ := live
      exact (fin (List.mem_toFinset.mp (by rw [h]; simp))).elim
    | succ k =>
      rcases live with ⟨u,U,a,rt,eq,_,fresh,tail⟩ | ⟨U,a,b,d,eq,_,_,ab,fresh,tail⟩
      · subst t
        have member : a ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
        have newWord : a ^^^ lcMask n ∉ ws := by
          intro h
          apply fresh
          rw [← eq, Nat.xor_comm]
          exact List.mem_toFinset.mpr h
        have proper : properWord (lcMask n) (a ^^^ lcMask n) := by
          rw [Nat.xor_comm]
          exact liveWordProper tail _ (Finset.mem_insert_self ..)
        have ok := lcUnary_pos (n := n) (ws := ws) (check := lcUSearch n fuel (u+1-1))
          nd eq (lcFresh_of proper newWord) newWord (by
            intro v vn ve
            apply ih vn (k := k) _ (by omega)
            simpa [ve, Nat.xor_comm a (lcMask n)] using tail)
        have ex : (ws.any fun a => lcUnary n ws a (lcUSearch n fuel (u+1-1))) = true :=
          List.any_eq_true.mpr ⟨a, member, ok⟩
        rw [ex]
        simp
      · have p := liveWordProper tail _ (Finset.mem_insert_self ..)
        have fm : binWord d a b ∉ ws.toFinset := eq ▸ fresh
        have ok := lcBinary_moves (check := lcUSearch n fuel t) nd ab eq p fm (by
          intro v vn ve
          apply ih vn (k := k) _ (by omega)
          simpa [ve] using tail)
        simp [ok]
private theorem lcUDemand {n k t : Nat} {ws : List Nat} (hs : lcUSearch n k t ws = true)
    (no : lcGoal n ∉ ws) : ws.length+t ≤ k+1 ∧ lcCov n t ws = lcGoal n := by
  cases k with
  | zero => simp [lcUSearch, no] at hs
  | succ k =>
    simp only [lcUSearch, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hs
    rcases hs with goal | ⟨⟨⟨⟨size, ht⟩, cov⟩, _⟩, _⟩
    · contradiction
    · exact ⟨size, cov⟩
private theorem lcUCovErase {n t a : Nat} {ws : List Nat} (mem : a ∈ ws) :
    lcCov n t ws = lcSep n t a ||| lcCov n t (ws.erase a) := by
  induction ws with
  | nil => simp at mem
  | cons x xs ih =>
    by_cases e : x = a
    · subst x; simp [lcCov]
    · have am : a ∈ xs := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      simp [lcCov, List.erase_cons_tail, e, ih am, Nat.or_left_comm, Nat.or_assoc, Nat.or_comm]
private theorem lcUAbsentCons {x z : Nat} {ws : List Nat} (h : x ≠ z ∧ x ∉ ws) : x ∉ z :: ws := by
  simpa only [List.mem_cons, not_or] using h
private theorem lcUFastUnSound {n k t a : Nat} {ws : List Nat} (am : a ∈ ws)
    (no : lcGoal n ∉ ws) (ht : 0 < t)
    (ih : ∀ {t : Nat} {s : List Nat}, lcUSearch n k t s = true → lcUFast n k t s = true)
    (hs : lcUnary n ws a (lcUSearch n k (t-1)) = true) :
    lcFastUn n t (k+2-(ws.length+t)) ws a (lcUFast n k (t-1)) = true := by
  let z := a ^^^ lcMask n
  change (lcFresh n ws z && (lcUSearch n k (t-1) (z :: ws.erase a) || lcUSearch n k (t-1) (z :: ws))) = true at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
  obtain ⟨fresh, move⟩ := hs
  simp only [lcFastUn, lcForceEq, ← show z = a ^^^ lcMask n from rfl, fresh, Bool.true_and,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases eq : z = lcGoal n
  · exact Or.inl eq
  right
  have noZ := Ne.symm eq
  have noR : lcGoal n ∉ ws.erase a := fun h => no (List.mem_of_mem_erase h)
  rcases move with drop | keep
  · left
    obtain ⟨_, cov⟩ := lcUDemand drop (by apply lcUAbsentCons; exact ⟨noZ,noR⟩)
    exact ⟨(Nat.or_comm ..).trans cov, ih drop⟩
  · right
    obtain ⟨size,cov⟩ := lcUDemand keep (by apply lcUAbsentCons; exact ⟨noZ,no⟩)
    simp only [List.length_cons] at size
    refine ⟨⟨by omega, ?_⟩, ih keep⟩
    rw [lcCov, lcUCovErase am] at cov
    simpa only [Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov
private theorem lcUFastBinSound {n k t a b z : Nat} {ws : List Nat} (am : a ∈ ws) (bm : b ∈ ws)
    (ab : a < b) (no : lcGoal n ∉ ws)
    (ih : ∀ {t : Nat} {s : List Nat}, lcUSearch n k t s = true → lcUFast n k t s = true)
    (hs : lcBin n ws a b z (lcUSearch n k t) = true) :
    lcFastBin n t (k+2-(ws.length+t)) ws ((ws.erase a).erase b)
      (lcCov n t ((ws.erase a).erase b)) a b z (lcUFast n k t) = true := by
  let rs := (ws.erase a).erase b
  change (lcFresh n ws z && (lcUSearch n k t (z::rs) || lcUSearch n k t (z::a::rs) ||
    lcUSearch n k t (z::b::rs) || lcUSearch n k t (z::ws))) = true at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
  obtain ⟨fresh, move⟩ := hs
  simp only [lcFastBin, lcForceEq, fresh, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  by_cases eq : z = lcGoal n
  · exact Or.inl eq
  right
  have noZ := Ne.symm eq
  have noR : lcGoal n ∉ rs := fun h => no (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  have br := (List.mem_erase_of_ne (Nat.ne_of_gt ab)).mpr bm
  have al := List.length_erase_of_mem am
  have bl : rs.length = (ws.erase a).length-1 := List.length_erase_of_mem br
  rcases move with ((drop | keepA) | keepB) | both
  · left; left
    obtain ⟨_, cov⟩ := lcUDemand drop (lcUAbsentCons ⟨noZ,noR⟩)
    exact ⟨(Nat.or_comm ..).trans cov, ih drop⟩
  · left; right
    have noA : lcGoal n ≠ a := fun e => no (e ▸ am)
    obtain ⟨size,cov⟩ := lcUDemand keepA (lcUAbsentCons ⟨noZ,lcUAbsentCons ⟨noA,noR⟩⟩)
    simp only [List.length_cons] at size
    refine ⟨by omega, Or.inl ⟨?_, ih keepA⟩⟩
    simpa only [lcCov, rs, Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov
  · left; right
    have noB : lcGoal n ≠ b := fun e => no (e ▸ bm)
    obtain ⟨size,cov⟩ := lcUDemand keepB (lcUAbsentCons ⟨noZ,lcUAbsentCons ⟨noB,noR⟩⟩)
    simp only [List.length_cons] at size
    refine ⟨by omega, Or.inr ⟨?_, ih keepB⟩⟩
    simpa only [lcCov, rs, Nat.or_assoc,Nat.or_left_comm,Nat.or_comm] using cov
  · right
    obtain ⟨size,_⟩ := lcUDemand both (lcUAbsentCons ⟨noZ,no⟩)
    simp only [List.length_cons] at size
    exact ⟨by omega, ih both⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lcUSearchToUFast {n k t : Nat} {ws : List Nat} (h : lcUSearch n k t ws = true) :
    lcUFast n k t ws = true := by
  induction k generalizing t ws with
  | zero => exact h
  | succ k ih =>
    simp only [lcUSearch, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    simp only [lcUFast, lcForceEq, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
      List.any_eq_true, decide_eq_true_eq, beq_iff_eq]
    by_cases hit : lcGoal n ∈ ws
    · exact Or.inl hit
    obtain ⟨pre, (⟨ht,a,am,un⟩ | ⟨a,am,b,bm,ab,bin⟩)⟩ := h.resolve_left hit
    · exact Or.inr ⟨pre, Or.inl ⟨ht,a,am,lcUFastUnSound am hit ht ih un⟩⟩
    · refine Or.inr ⟨pre, Or.inr ⟨a,am,b,bm,ab,?_⟩⟩
      exact bin.imp (lcUFastBinSound am bm ab hit ih) (lcUFastBinSound am bm ab hit ih)

namespace Grade
def Floor (m : Nat) (pins : List Nat) (g lower maxt : Nat) : Prop :=
  ∀ n t, t≤maxt → build m g n t (insert 0 (insert m pins.toFinset)) → lower≤n
theorem mapBuild {m g n t S} (f : Fin q → Fin q) (h : build m g n t S) :
    build (relabel f m) (relabel f g) n t (S.image (relabel f)) := by
  induction n generalizing t S with
  | zero => exact Finset.mem_image.mpr ⟨g,h,rfl⟩
  | succ n ih =>
    rcases h with h|⟨pos,a,ha,tl⟩|⟨a,ha,b,hb,d,tl⟩
    · exact Or.inl (ih h)
    · refine Or.inr (Or.inl ⟨pos,_,Finset.mem_image_of_mem _ ha,?_⟩)
      have r := ih tl
      rwa [Finset.image_insert,relabelXor] at r
    · refine Or.inr (Or.inr ⟨_,Finset.mem_image_of_mem _ ha,_,Finset.mem_image_of_mem _ hb,d,?_⟩)
      have r := ih tl
      have eq : relabel f (binWord d a b) = binWord d (relabel f a) (relabel f b) := by
        cases d
        · exact relabelAnd ..
        · exact relabelOr ..
      rwa [Finset.image_insert,eq] at r
theorem packedFloor {n fuel maxt : Nat} {pins : List Nat} (hm : ∀ w ∈ pins, Masked (lcMask n) w)
    (nd : pins.Nodup) (p : properWord (lcMask n) (lcGoal n))
    (closed : ∀ t≤maxt, treeBlock 0 (2^pins.length)
      (fun i => !lcUFast n fuel t (rootWords pins i)) = true) :
    Floor (lcMask n) pins (lcGoal n) (fuel+1) maxt := by
  intro k t ht h
  by_contra! small
  have all : ∀ w∈insert 0 (insert (lcMask n) pins.toFinset), Masked (lcMask n) w := by
    intro w hw
    simp only [Finset.mem_insert,List.mem_toFinset] at hw
    rcases hw with rfl|rfl|hw
    · simp [Masked]
    · simp [Masked]
    · exact hm w hw
  obtain ⟨j,hj,u,hu,S,sub,live⟩ := compress p all h
  have ss : S ⊆ pins.toFinset := by
    intro w hw
    rcases Finset.mem_insert.mp (sub hw) with h|hs
    · exact ((liveWordProper live w hw).1 h).elim
    rcases Finset.mem_insert.mp hs with h|hs
    · exact ((liveWordProper live w hw).2 h).elim
    exact hs
  obtain ⟨i,hi,eq⟩ := rootToken pins S
  rw [Finset.inter_eq_right.mpr ss] at eq
  have neg := treeBlock_at (closed u (by omega)) (Nat.zero_le i) (by simpa using hi)
  have yes := lcUSearchToUFast (lcUSearchSound ((rootWordSublist pins i).nodup nd)
    (eq.symm ▸ live) (fuel:=fuel) (by omega))
  change (!lcUFast n fuel u (rootWords pins i)) = true at neg
  rw [yes] at neg
  contradiction
theorem floorRelabel {m g l t} {pins : List Nat} (f : Fin q → Fin q)
    {m' g' : Nat} {ps : List Nat} (upper : Floor m' ps g' l t)
    (mm : relabel f m = m') (gg : relabel f g = g') (pp : pins.map (relabel f) = ps) :
    Floor m pins g l t := by
  intro n b hb build
  have h := mapBuild f build
  have eq : pins.toFinset.image (relabel f) = ps.toFinset := by
    rw [← pp]
    ext x
    simp
  rw [mm,gg,Finset.image_insert,Finset.image_insert,relabelZero,mm,eq] at h
  exact upper n b hb h
theorem atRoot {mask goal m l t k} {S : Finset Nat} {pins : List Nat}
    (h : Floor m pins (goal &&& m) l t) (live : LiveWord mask goal k t S)
    (sub : mask &&& m = m) (proper : ¬maskedFlat m goal)
    (provides : projectedStock m S ⊆ insert 0 (insert m pins.toFinset)) :
    l + (flatSet m S).card ≤ k := by
  obtain ⟨n,cap,b⟩ := projected live m sub proper
  have lb := h n t le_rfl (monotone provides le_rfl b)
  omega
end Grade

def lcUAtom (n k t : Nat) (ws : List Nat) (a : Nat) : Bool :=
  let spare := k+2-(ws.length+t)
  (decide (0 < t) && lcFastUn n t spare ws a (lcUFast n k (t-1))) ||
  ws.any (fun b => decide (a<b) &&
    (let rs := (ws.erase a).erase b
     lcForce (lcCov n t rs) fun base =>
       lcFastBin n t spare ws rs base a b (a &&& b) (lcUFast n k t) ||
       lcFastBin n t spare ws rs base a b (a ||| b) (lcUFast n k t)))
theorem lcUFront {n k t : Nat} {ws : List Nat}
    (absent : ws.contains (lcGoal n) = false)
    (atoms : ∀ a ∈ ws, lcUAtom n k t ws a = false) :
    lcUFast n (k+1) t ws = false := by
  apply Bool.eq_false_iff.mpr
  intro hx
  rw [lcUFast] at hx
  simp only [absent, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hx
  rcases hx.2 with branch | branch
  · obtain ⟨ht, ha⟩ := branch
    obtain ⟨a, mem, pos⟩ := List.any_eq_true.mp ha
    have bad := atoms a mem
    simp [lcUAtom, ht, pos] at bad
  · obtain ⟨a, mem, pos⟩ := List.any_eq_true.mp branch
    have bad := atoms a mem
    simp [lcUAtom, pos] at bad
theorem gradeAtomGate {n k t b i} (absent : (rootWords b i).contains (lcGoal n) = false)
    (atoms : treeBlock 0 (rootWords b i).length
      (fun j => !lcUAtom n k t (rootWords b i) ((rootWords b i).getD j 0)) = true) :
    treeBlock i 1 (fun j => !lcUFast n (k+1) t (rootWords b j)) = true := by
  have h : lcUFast n (k+1) t (rootWords b i) = false := by
    apply lcUFront absent
    intro a mem
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    have r := treeBlock_at atoms (Nat.zero_le j) (by simpa using hj)
    simpa only [List.getD_eq_getElem _ _ hj,Bool.not_eq_true'] using r
  change (!lcUFast n (k+1) t (rootWords b i) && true) = true
  simp [h]
namespace Grade
theorem relabelSupply {m g l t} {pins : List Nat} (f : Fin q → Fin q)
    {m' g' : Nat} {ps : List Nat} (upper : Floor m' ps g' l t)
    (mm : relabel f m = m') (gg : relabel f g = g')
    (supply : (pins.map (relabel f)).toFinset ⊆ ps.toFinset) : Floor m pins g l t := by
  intro n b hb bd
  have hh := mapBuild f bd
  rw [mm,gg,Finset.image_insert,Finset.image_insert,relabelZero,mm] at hh
  apply upper n b hb (monotone ?_ le_rfl hh)
  apply Finset.insert_subset_insert
  apply Finset.insert_subset_insert
  intro w hw
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
  exact supply (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp ha)))
end Grade

def gradeChoice (n k t : Nat) (ws : List Nat) (a j : Nat) : Bool :=
  let spare := k+2-(ws.length+t)
  if j=0 then decide (0<t) && lcFastUn n t spare ws a (lcUFast n k (t-1))
  else
    let b := ws.getD ((j-1)/2) 0
    let z := if (j-1) % 2=0 then a &&& b else a ||| b
    let rs := (ws.erase a).erase b
    decide (a<b) && lcFastBin n t spare ws rs (lcCov n t rs) a b z (lcUFast n k t)
theorem gradeBranch {n k t a ws} (h : treeBlock 0 (2*ws.length+1) (fun j => !gradeChoice n k t ws a j) = true) :
    lcUAtom n k t ws a = false := by
  have each (j : Nat) (hj : j<2*ws.length+1) : gradeChoice n k t ws a j = false := by
    have r := treeBlock_at h (Nat.zero_le j) (by simpa using hj)
    simpa only [Bool.not_eq_true'] using r
  apply Bool.eq_false_iff.mpr
  intro bad
  rcases Bool.or_eq_true_iff.mp bad with un|blocks
  · have bad0 : gradeChoice n k t ws a 0 = true := un
    exact Bool.noConfusion ((each 0 (by omega)).symm.trans bad0)
  · obtain ⟨b,hb,ok⟩ := List.any_eq_true.mp blocks
    have ab := (Bool.and_eq_true_iff.mp ok).1
    have yes := (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
    simp only [lcForceEq] at yes
    rcases Bool.or_eq_true_iff.mp yes with pos|pos
    · have no := each (2*i+1) (by omega)
      have d : (2*i+1-1)/2=i := by omega
      have mo : (2*i+1-1) % 2=0 := by omega
      simp only [gradeChoice,show 2*i+1≠0 by omega,ite_false,d,mo,ite_true,List.getD_eq_getElem _ _ hi,ab,Bool.true_and,pos] at no
      contradiction
    · have no := each (2*i+2) (by omega)
      have d : (2*i+2-1)/2=i := by omega
      have mo : (2*i+2-1) % 2=1 := by omega
      simp only [gradeChoice,show 2*i+2≠0 by omega,ite_false,d,mo,List.getD_eq_getElem _ _ hi,ab,Bool.true_and] at no
      simp [pos] at no

theorem gradeBlock {a n : Nat} {f : Nat → Bool} (all : ∀ i : Nat, a ≤ i → i < a + n → f i = true) : treeBlock a n f = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (f a && treeBlock (a+1) n f)=true
    exact Bool.and_eq_true_iff.mpr ⟨all a le_rfl (by omega),ih (fun i l r => all i (by omega) (by omega))⟩
theorem gradeHalves {f : Nat → Bool} (a n : Nat) (left : treeBlock a (n/2) f = true)
    (right : treeBlock (a+n/2) (n-n/2) f = true) : treeBlock a n f = true := by
  have h := @treeBlock_merge a (n/2) (n-n/2) f left right
  rwa [Nat.add_sub_of_le (Nat.div_le_self ..)] at h
def gradeJoint (n k t : Nat) (ws : List Nat) (v : Nat) :=
  let stride := 2*ws.length+1
  !gradeChoice n k t ws (ws.getD (v/stride) 0) (v%stride)
theorem gradePairRoot {n k t b i} (absent : (rootWords b i).contains (lcGoal n) = false)
    (all : treeBlock 0 ((rootWords b i).length * (2*(rootWords b i).length+1))
        (gradeJoint n k t (rootWords b i)) = true) :
    treeBlock i 1 (fun j => !lcUFast n (k+1) t (rootWords b j)) = true := by
  let ws := rootWords b i
  let d := 2*ws.length+1
  have hd : 0<d := by simp [d]
  have h : lcUFast n (k+1) t ws = false := by
    apply lcUFront absent
    intro a mem
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    apply gradeBranch
    apply gradeBlock
    intro c _ upper
    have hc : c<d := by simpa [d] using upper
    have lim : j*d+c < ws.length*d := calc
      _ < j*d+d := by omega
      _ = (j+1)*d := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hj
    have ok := treeBlock_at all (i:=j*d+c) (Nat.zero_le _) (by simpa [ws,d] using lim)
    change (!gradeChoice n k t ws (ws.getD ((j*d+c)/d) 0) ((j*d+c)%d)) = true at ok
    have div : (j*d+c)/d=j := by rw [Nat.mul_comm j d,Nat.mul_add_div hd,Nat.div_eq_of_lt hc,Nat.add_zero]
    have mo : (j*d+c)%d=c := by simp [Nat.add_mod,Nat.mod_eq_of_lt hc]
    have hjw : j<ws.length := hj
    simpa only [div,mo,List.getD_eq_getElem _ _ hjw] using ok
  change (!lcUFast n (k+1) t ws && true) = true
  simp [h]

namespace GradedFace
def light (n k : Nat) (pins hard : List Nat) (t i : Nat) :=
  (t == 1 && hard.contains i) || !lcUFast n (k+1) t (rootWords pins i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem floor {r n k m g : Nat} {raw pins hard : List Nat} (s : Fin r → Fin r)
    (sM : relabel s m=lcMask n) (sG : relabel s g=lcGoal n) (sW : raw.map (relabel s)=pins)
    (wm : pins.all (fun w => (w &&& lcMask n)==w)=true) (nd : pins.Nodup)
    (proper : properWord (lcMask n) (lcGoal n))
    (easy : ∀ t≤1, treeBlock 0 (2^pins.length) (light n k pins hard t)=true)
    (heavy : ∀ i∈hard, treeBlock i 1 (fun j => !lcUFast n (k+1) 1 (rootWords pins j))=true) :
    Grade.Floor m raw g ((k+1)+1) 1 := by
  apply Grade.floorRelabel s _ sM sG sW
  apply Grade.packedFloor (stockMaskedOfCheck wm) nd proper
  intro t ht
  apply gradeBlock
  intro i _ hi
  have e := treeBlock_at (easy t ht) (i:=i) (Nat.zero_le _) hi
  simp only [light,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at e
  rcases e with ⟨rfl,mem⟩|e
  · exact treeBlock_at (heavy i mem) le_rfl (Nat.lt_succ_self _)
  · exact e
namespace gc371723s329
def index (i : Fin 36) : Fin 36 := Fin.ofNat _ (([0,0,0,1,1,1,10,10,10,13,13,13,16,16,16,18,18,18,3,11,15,3,11,15,3,11,15,3,11,15,3,11,15,3,11,15] : List Nat).getD i.val 0)
def pins : List Nat := [9817030719,39268380672,19634090040,9817263616]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete : Grade.Floor 371723 [11,360448,67586,270344] 336899 8 1 := by
  apply GradedFace.floor (n:=18) (k:=6) (pins:=pins) (hard:=[]) index (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel)
  · intro t ht
    interval_cases t
    · change treeBlock 0 16 _=true
      apply gradeHalves
      all_goals as_aux_lemma => decide +kernel
    · change treeBlock 0 16 _=true
      iterate 3 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
  · simp
end gc371723s329
end GradedFace
theorem gc371723s329Raw : Grade.Floor 371723 [11,360448,67586,270344] 336899 8 1 := GradedFace.gc371723s329.complete
namespace GradedFace
namespace gc506895s364
def index (i : Fin 72) : Fin 72 := Fin.ofNat _ (([0,0,0,0,0,0,1,1,1,1,1,1,10,10,10,10,10,10,13,13,13,13,13,13,16,16,16,16,16,16,18,18,18,18,18,18,2,3,11,12,15,17,2,3,11,12,15,17,2,3,11,12,15,17,2,3,11,12,15,17,2,3,11,12,15,17,2,3,11,12,15,17] : List Nat).getD i.val 0)
def pins : List Nat := [(3195660*2^48+53601208627200),(12782640*2^48+214473470115840),(4260880*2^48+71468256063551),(1065220*2^48+17868120920000),(532610*2^48+9001194225664)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete : Grade.Floor 506895 [15360,491520,33793,67586,270344] 336899 9 1 := by
  apply GradedFace.floor (n:=36) (k:=7) (pins:=pins) (hard:=[31]) index (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel)
  · intro t ht
    interval_cases t
    · change treeBlock 0 32 _=true
      iterate 2 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
    · change treeBlock 0 32 _=true
      iterate 4 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl
    apply gradePairRoot (k:=7) (by decide +kernel)
    iterate 5 (all_goals apply gradeHalves)
    all_goals as_aux_lemma => decide +kernel
end gc506895s364
end GradedFace
theorem gc506895s364Raw : Grade.Floor 506895 [15360,491520,33793,67586,270344] 336899 9 1 := GradedFace.gc506895s364.complete
namespace GradedFace
namespace gc473536s204
def index (i : Fin 40) : Fin 40 := Fin.ofNat _ (([6,6,6,6,7,7,7,7,13,13,13,13,16,16,16,16,18,18,18,18,8,11,12,17,8,11,12,17,8,11,12,17,8,11,12,17,8,11,12,17] : List Nat).getD i.val 0)
def pins : List Nat := [439804235520,586406686720,146601472015,879608463600]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete : Grade.Floor 473536 [14336,458752,67648,135296] 336064 8 1 := by
  apply GradedFace.floor (n:=20) (k:=6) (pins:=pins) (hard:=[15]) index (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel)
  · intro t ht
    interval_cases t
    · change treeBlock 0 16 _=true
      apply gradeHalves
      all_goals as_aux_lemma => decide +kernel
    · change treeBlock 0 16 _=true
      iterate 3 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl
    apply gradePairRoot (k:=6) (by decide +kernel)
    iterate 5 (all_goals apply gradeHalves)
    all_goals as_aux_lemma => decide +kernel
end gc473536s204
end GradedFace
theorem gc473536s204Raw : Grade.Floor 473536 [14336,458752,67648,135296] 336064 8 1 := GradedFace.gc473536s204.complete
namespace GradedFace
namespace gc439725s391
def index (i : Fin 72) : Fin 72 := Fin.ofNat _ (([0,0,0,0,0,0,5,5,5,5,5,5,7,7,7,7,7,7,10,10,10,10,10,10,13,13,13,13,13,13,18,18,18,18,18,18,2,3,8,12,15,17,2,3,8,12,15,17,2,3,8,12,15,17,2,3,8,12,15,17,2,3,8,12,15,17,2,3,8,12,15,17] : List Nat).getD i.val 0)
def pins : List Nat := [(798915*2^48+13400297963583),(1065220*2^48+17867064213440),(2130440*2^48+35735201382400),(10918505*2^48+183137405759488),(1597830*2^48+26869298626560)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete : Grade.Floor 439725 [13,416,13312,135300,270600] 271521 9 1 := by
  apply GradedFace.floor (n:=36) (k:=7) (pins:=pins) (hard:=[31]) index (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel)
  · intro t ht
    interval_cases t
    · change treeBlock 0 32 _=true
      iterate 2 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
    · change treeBlock 0 32 _=true
      iterate 4 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl
    apply gradePairRoot (k:=7) (by decide +kernel)
    iterate 5 (all_goals apply gradeHalves)
    all_goals as_aux_lemma => decide +kernel
end gc439725s391
end GradedFace
theorem gc439725s391Raw : Grade.Floor 439725 [13,416,13312,135300,270600] 271521 9 1 := GradedFace.gc439725s391.complete
namespace GradedFace
namespace gc507360s364
def index (i : Fin 70) : Fin 70 := Fin.ofNat _ (([5,5,5,5,5,6,6,6,6,6,7,7,7,7,7,10,10,10,10,10,13,13,13,13,13,16,16,16,16,16,18,18,18,18,18,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17] : List Nat).getD i.val 0)
def pins : List Nat := [(811800*2^48+217909494251520),(3247203*2^48+27247238971392),(1082401*2^48+9070971944991),(270600*2^48+72637527098336),(135300*2^48+36351561957376)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete : Grade.Floor 507360 [15360,491520,33824,67648,270592] 337120 9 1 := by
  apply GradedFace.floor (n:=35) (k:=7) (pins:=pins) (hard:=[31]) index (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel)
  · intro t ht
    interval_cases t
    · change treeBlock 0 32 _=true
      iterate 2 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
    · change treeBlock 0 32 _=true
      iterate 4 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl
    apply gradePairRoot (k:=7) (by decide +kernel)
    iterate 5 (all_goals apply gradeHalves)
    all_goals as_aux_lemma => decide +kernel
end gc507360s364
end GradedFace
theorem gc507360s364Raw : Grade.Floor 507360 [15360,491520,33824,67648,270592] 337120 9 1 := GradedFace.gc507360s364.complete
namespace GradedFace
namespace gc507360s238
def index (i : Fin 70) : Fin 70 := Fin.ofNat _ (([5,5,5,5,5,6,6,6,6,6,7,7,7,7,7,10,10,10,10,10,13,13,13,13,13,16,16,16,16,16,18,18,18,18,18,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17] : List Nat).getD i.val 0)
def pins : List Nat := [(135300*2^48+36318243487743),(811800*2^48+217909494251520),(3247203*2^48+27247238971392),(1082401*2^48+9070971944991),(270600*2^48+72637527098336),(2706002*2^48+163414915709952)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete : Grade.Floor 507360 [480,15360,491520,33824,67648,135296] 337120 9 1 := by
  apply GradedFace.floor (n:=35) (k:=7) (pins:=pins) (hard:=[59, 61, 62, 63]) index (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel)
  · intro t ht
    interval_cases t
    · change treeBlock 0 64 _=true
      iterate 3 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
    · change treeBlock 0 64 _=true
      iterate 5 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    all_goals apply gradePairRoot (k:=7) (by decide +kernel)
    all_goals iterate 5 (all_goals apply gradeHalves)
    all_goals as_aux_lemma => decide +kernel
end gc507360s238
end GradedFace
theorem gc507360s238Raw : Grade.Floor 507360 [480,15360,491520,33824,67648,135296] 337120 9 1 := GradedFace.gc507360s238.complete
namespace GradedFace
namespace gc507360s492
def index (i : Fin 70) : Fin 70 := Fin.ofNat _ (([5,5,5,5,5,6,6,6,6,6,7,7,7,7,7,10,10,10,10,10,13,13,13,13,13,16,16,16,16,16,18,18,18,18,18,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17,8,11,12,15,17] : List Nat).getD i.val 0)
def pins : List Nat := [(811800*2^48+217909494251520),(3247203*2^48+27247238971392),(1082401*2^48+9070971944991),(270600*2^48+72637527098336),(2706002*2^48+163414915709952),(135300*2^48+36351561957376)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete : Grade.Floor 507360 [15360,491520,33824,67648,135296,270592] 337120 9 1 := by
  apply GradedFace.floor (n:=35) (k:=7) (pins:=pins) (hard:=[31, 47, 55, 59, 63]) index (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel)
  · intro t ht
    interval_cases t
    · change treeBlock 0 64 _=true
      iterate 3 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
    · change treeBlock 0 64 _=true
      iterate 5 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    all_goals apply gradePairRoot (k:=7) (by decide +kernel)
    all_goals iterate 5 (all_goals apply gradeHalves)
    all_goals as_aux_lemma => decide +kernel
end gc507360s492
end GradedFace
theorem gc507360s492Raw : Grade.Floor 507360 [15360,491520,33824,67648,135296,270592] 337120 9 1 := GradedFace.gc507360s492.complete
namespace GradedFace
namespace gc14057901s171
def index (i : Fin 70) : Fin 70 := Fin.ofNat _ (([0,0,0,0,0,5,5,5,5,5,7,7,7,7,7,18,18,18,18,18,20,20,20,20,20,22,22,22,22,22,23,23,23,23,23,2,3,8,15,17,2,3,8,15,17,2,3,8,15,17,2,3,8,15,17,2,3,8,15,17,2,3,8,15,17,2,3,8,15,17] : List Nat).getD i.val 0)
def pins : List Nat := [(405900*2^48+108954730364959),(541200*2^48+145272973852640),(3247203*2^48+27212913803264),(1082401*2^48+9071003436031),(2300102*2^48+54461225532416)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete : Grade.Floor 14057901 [13,416,425984,1081377,4325508] 13893793 9 1 := by
  apply GradedFace.floor (n:=35) (k:=7) (pins:=pins) (hard:=[31]) index (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel)
  · intro t ht
    interval_cases t
    · change treeBlock 0 32 _=true
      iterate 2 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
    · change treeBlock 0 32 _=true
      iterate 4 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl
    apply gradePairRoot (k:=7) (by decide +kernel)
    iterate 5 (all_goals apply gradeHalves)
    all_goals as_aux_lemma => decide +kernel
end gc14057901s171
end GradedFace
theorem gc14057901s171Raw : Grade.Floor 14057901 [13,416,425984,1081377,4325508] 13893793 9 1 := GradedFace.gc14057901s171.complete
namespace GradedFace
namespace gc14070797s429
def index (i : Fin 70) : Fin 70 := Fin.ofNat _ (([0,0,0,0,0,10,10,10,10,10,13,13,13,13,13,18,18,18,18,18,20,20,20,20,20,22,22,22,22,22,23,23,23,23,23,2,3,12,15,17,2,3,12,15,17,2,3,12,15,17,2,3,12,15,17,2,3,12,15,17,2,3,12,15,17,2,3,12,15,17] : List Nat).getD i.val 0)
def pins : List Nat := [(405900*2^48+108954730364959),(541200*2^48+145272973852640),(3247203*2^48+27212913803264),(1082401*2^48+9071003436031),(2841302*2^48+199734199320576),(270600*2^48+72669773954048)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete : Grade.Floor 14070797 [13,13312,425984,1082369,4329476,8658952] 13902849 8 1 := by
  apply GradedFace.floor (n:=35) (k:=6) (pins:=pins) (hard:=[31, 47, 55, 63]) index (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel)
  · intro t ht
    interval_cases t
    · change treeBlock 0 64 _=true
      iterate 3 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
    · change treeBlock 0 64 _=true
      iterate 5 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    all_goals apply gradePairRoot (k:=6) (by decide +kernel)
    all_goals iterate 5 (all_goals apply gradeHalves)
    all_goals as_aux_lemma => decide +kernel
end gc14070797s429
end GradedFace
theorem gc14070797s429Raw : Grade.Floor 14070797 [13,13312,425984,1082369,4329476,8658952] 13902849 8 1 := GradedFace.gc14070797s429.complete
namespace GradedFace
namespace gc14694862s455
def index (i : Fin 70) : Fin 70 := Fin.ofNat _ (([1,1,1,1,1,6,6,6,6,6,7,7,7,7,7,13,13,13,13,13,21,21,21,21,21,22,22,22,22,22,23,23,23,23,23,2,3,8,11,12,2,3,8,11,12,2,3,8,11,12,2,3,8,11,12,2,3,8,11,12,2,3,8,11,12,2,3,8,11,12] : List Nat).getD i.val 0)
def pins : List Nat := [(405900*2^48+108954730364959),(541200*2^48+145272973852640),(3247203*2^48+27212913803264),(1082401*2^48+9071003436031),(2300102*2^48+54461225532416),(811800*2^48+217942747742208)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem complete : Grade.Floor 14694862 [14,448,14336,2099266,4198532,8397064] 14688450 8 1 := by
  apply GradedFace.floor (n:=35) (k:=6) (pins:=pins) (hard:=[31, 47, 55, 63]) index (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel)
  · intro t ht
    interval_cases t
    · change treeBlock 0 64 _=true
      iterate 3 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
    · change treeBlock 0 64 _=true
      iterate 5 (all_goals apply gradeHalves)
      all_goals as_aux_lemma => decide +kernel
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    all_goals apply gradePairRoot (k:=6) (by decide +kernel)
    all_goals iterate 5 (all_goals apply gradeHalves)
    all_goals as_aux_lemma => decide +kernel
end gc14694862s455
end GradedFace
theorem gc14694862s455Raw : Grade.Floor 14694862 [14,448,14336,2099266,4198532,8397064] 14688450 8 1 := GradedFace.gc14694862s455.complete

namespace GradedFace
def source25 (ls : List Nat) (i : Fin 25) : Fin 25 := Fin.ofNat _ (ls.getD i.val 0)
end GradedFace
theorem gc372064s106Raw : Grade.Floor 372064 [352,360448,33824,67648] 336992 8 1 :=
  Grade.relabelSupply (GradedFace.source25 [18,16,0,15,0,0,0,0,0,0,13,11,0,10,0,8,6,0,5,0,0,0,0,0,0]) gc371723s329Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc371723s105Raw : Grade.Floor 371723 [11,360448,33793,67586] 336899 8 1 :=
  Grade.relabelSupply (GradedFace.source25 [18,16,2,15,2,2,2,2,2,2,13,11,2,10,2,3,1,2,0,2,2,2,2,2,2]) gc371723s329Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc371723s332Raw : Grade.Floor 371723 [11264,360448,67586,270344] 336899 8 1 :=
  Grade.relabelSupply (GradedFace.source25 [10,13,2,11,2,2,2,2,2,2,0,3,2,1,2,15,18,2,16,2,2,2,2,2,2]) gc371723s329Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc372064s330Raw : Grade.Floor 372064 [352,360448,67648,270592] 336992 8 1 :=
  Grade.relabelSupply (GradedFace.source25 [5,6,0,8,0,0,0,0,0,0,10,11,0,13,0,15,16,0,18,0,0,0,0,0,0]) gc371723s329Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc371723s293Raw : Grade.Floor 371723 [11,11264,33793,270344] 336899 8 1 :=
  Grade.relabelSupply (GradedFace.source25 [1,0,2,3,2,2,2,2,2,2,16,15,2,18,2,11,10,2,13,2,2,2,2,2,2]) gc371723s329Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc372064s300Raw : Grade.Floor 372064 [11264,360448,33824,270592] 336992 8 1 :=
  Grade.relabelSupply (GradedFace.source25 [16,18,0,15,0,0,0,0,0,0,6,8,0,5,0,11,13,0,10,0,0,0,0,0,0]) gc371723s329Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc372064s102Raw : Grade.Floor 372064 [352,11264,33824,67648] 336992 8 1 :=
  Grade.relabelSupply (GradedFace.source25 [13,10,0,11,0,0,0,0,0,0,18,15,0,16,0,8,5,0,6,0,0,0,0,0,0]) gc371723s329Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc371723s300Raw : Grade.Floor 371723 [11264,360448,33793,270344] 336899 8 1 :=
  Grade.relabelSupply (GradedFace.source25 [16,18,2,15,2,2,2,2,2,2,1,3,2,0,2,11,13,2,10,2,2,2,2,2,2]) gc371723s329Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc371723s101Raw : Grade.Floor 371723 [11,11264,33793,67586] 336899 8 1 :=
  Grade.relabelSupply (GradedFace.source25 [13,10,2,11,2,2,2,2,2,2,18,15,2,16,2,3,0,2,1,2,2,2,2,2,2]) gc371723s329Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc372064s294Raw : Grade.Floor 372064 [352,11264,33824,270592] 336992 8 1 :=
  Grade.relabelSupply (GradedFace.source25 [6,5,0,8,0,0,0,0,0,0,16,15,0,18,0,11,10,0,13,0,0,0,0,0,0]) gc371723s329Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc372064s332Raw : Grade.Floor 372064 [11264,360448,67648,270592] 336992 8 1 :=
  Grade.relabelSupply (GradedFace.source25 [10,13,0,11,0,0,0,0,0,0,5,8,0,6,0,15,18,0,16,0,0,0,0,0,0]) gc371723s329Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc912411s357Raw : Grade.Floor 912411 [27,27648,33793,67586,270344] 336899 9 1 :=
  Grade.relabelSupply (GradedFace.source25 [16,18,19,15,2,2,2,2,2,2,1,3,4,0,2,11,13,14,10,2,2,2,2,2,2]) gc506895s364Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc912411s361Raw : Grade.Floor 912411 [27,884736,33793,67586,270344] 336899 9 1 :=
  Grade.relabelSupply (GradedFace.source25 [10,13,14,11,2,2,2,2,2,2,0,3,4,1,2,15,18,19,16,2,2,2,2,2,2]) gc506895s364Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc506895s361Raw : Grade.Floor 506895 [15,491520,33793,67586,270344] 336899 9 1 :=
  Grade.relabelSupply (GradedFace.source25 [10,13,12,11,4,4,4,4,4,4,0,3,2,1,4,15,18,17,16,4,4,4,4,4,4]) gc506895s364Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc913248s364Raw : Grade.Floor 913248 [27648,884736,33824,67648,270592] 336992 9 1 :=
  Grade.relabelSupply (GradedFace.source25 [5,6,9,8,0,0,0,0,0,0,10,11,14,13,0,15,16,19,18,0,0,0,0,0,0]) gc506895s364Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc506895s357Raw : Grade.Floor 506895 [15,15360,33793,67586,270344] 336899 9 1 :=
  Grade.relabelSupply (GradedFace.source25 [16,18,17,15,4,4,4,4,4,4,1,3,2,0,4,11,13,12,10,4,4,4,4,4,4]) gc506895s364Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc912411s364Raw : Grade.Floor 912411 [27648,884736,33793,67586,270344] 336899 9 1 :=
  Grade.relabelSupply (GradedFace.source25 [0,1,4,3,2,2,2,2,2,2,10,11,14,13,2,15,16,19,18,2,2,2,2,2,2]) gc506895s364Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc913248s362Raw : Grade.Floor 913248 [864,884736,33824,67648,270592] 336992 9 1 :=
  Grade.relabelSupply (GradedFace.source25 [10,13,14,11,0,0,0,0,0,0,5,8,9,6,0,15,18,19,16,0,0,0,0,0,0]) gc506895s364Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc913248s358Raw : Grade.Floor 913248 [864,27648,33824,67648,270592] 336992 9 1 :=
  Grade.relabelSupply (GradedFace.source25 [16,18,19,15,0,0,0,0,0,0,6,8,9,5,0,11,13,14,10,0,0,0,0,0,0]) gc506895s364Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc473550s395Raw : Grade.Floor 473550 [14,448,458752,135300,270600] 336066 9 1 :=
  Grade.relabelSupply (GradedFace.source25 [1,0,2,3,0,6,0,7,8,0,16,0,17,18,0,11,0,12,13,0,0,0,0,0,0]) gc439725s391Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem gc14057901s171Closes751Raw {k : Nat} (cap : k≤11)
    (raw : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 751).toFinset) : False := by
  have h := Grade.atRoot gc14057901s171Raw raw (by decide +kernel) (by unfold maskedFlat; decide +kernel) (by decide +kernel)
  change 9+3≤k at h
  omega

def gradeClosed : List Nat := [503,507,509,510,759,763,765,767,887,891,893,894,951,955,957,958,983,987,989,990,1021]

theorem closeRawGrade {i m l k : Nat} {rs : List Nat}
    (floor : Grade.Floor m rs (16065763 &&& m) l 1)
    (sub : 33554431 &&& m = m) (proper : ¬maskedFlat m 16065763)
    (sup : projectedStock m (rootWords full123883Raw i).toFinset ⊆ insert 0 (insert m rs.toFinset))
    (bound : 11 < l+(flatSet m (rootWords full123883Raw i).toFinset).card) (cap : k ≤ 11)
    (raw : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw i).toFinset) : False := by
  have h := Grade.atRoot floor raw sub proper sup
  omega
theorem easyRaw {i k : Nat} (which : i∈gradeClosed) (cap : k≤11)
    (raw : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw i).toFinset) : False := by
  simp only [gradeClosed,List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply closeRawGrade (i:=503) gc912411s357Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=507) gc912411s361Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=509) gc913248s364Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=510) gc912411s364Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=759) gc372064s102Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=763) gc372064s106Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=765) gc473536s204Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=767) gc507360s238Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=887) gc506895s357Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=891) gc506895s361Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=893) gc507360s364Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=894) gc506895s364Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=951) gc371723s293Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=955) gc473550s395Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=957) gc372064s300Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=958) gc371723s300Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=983) gc439725s391Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=987) gc371723s329Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=989) gc372064s332Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=990) gc371723s332Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · apply closeRawGrade (i:=1021) gc507360s492Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel

namespace Mono
def monoBuild (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => monoBuild m g n s ∨

    (∃ a ∈ s, ∃ b ∈ s, ∃ d, monoBuild m g n (insert (binWord d a b) s))
theorem monoPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : monoBuild m g n s) : monoBuild m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩
def moFresh (n : Nat) (ws : List Nat) (z : Nat) : Bool :=
  z != 0 && z != n && !ws.contains z
def moBin (n : Nat) (ws : List Nat) (a b z : Nat) (check : List Nat → Bool) : Bool :=
  moFresh n ws z &&
    (let rs := (ws.erase a).erase b
     check (z :: rs) || check (z :: a :: rs) || check (z :: b :: rs) || check (z :: ws))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem moFresh_of {n z : Nat} {ws : List Nat} (p : properWord n z) (h : z ∉ ws) :
    moFresh n ws z = true := by
  simp [moFresh, p.1, p.2, h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem moBin_pos {n : Nat} {ws : List Nat} {a b z : Nat} {U : Finset Nat}
    {check : List Nat → Bool} (nd : ws.Nodup) (_ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U))
    (fresh : moFresh n ws z = true) (hz : z ∉ ws)
    (cont : ∀ v : List Nat, v.Nodup → v.toFinset = insert z U → check v = true) :
    moBin n ws a b z check = true := by
  let r := (ws.erase a).erase b
  have rn : r.Nodup := (nd.erase a).erase b
  have ar : a ∉ r := fun h => (List.Nodup.not_mem_erase nd) (List.mem_of_mem_erase h)
  have br : b ∉ r := List.Nodup.not_mem_erase (nd.erase a)
  have zr : z ∉ r := fun h => hz (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  have za : z ≠ a := by
    intro h
    subst z
    exact hz (List.mem_toFinset.mp (by rw [eq]; simp))
  have zb : z ≠ b := by
    intro h
    subst z
    exact hz (List.mem_toFinset.mp (by rw [eq]; simp))
  have rs : r.toFinset = (U.erase a).erase b := by
    dsimp [r]
    rw [eraseWordSet (nd.erase a), eraseWordSet nd, eq]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert]
    tauto
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · have ok := cont (z :: ws) (List.nodup_cons.mpr ⟨hz, nd⟩) (by simp [eq, ha, hb])
    simp [moBin, fresh, ok]
  · have ok := cont (z :: a :: r) (by simp [List.nodup_cons, za, zr, ar, rn]) (by
      simp only [List.toFinset_cons, rs]
      rw [Finset.erase_eq_of_notMem (fun h => hb (Finset.mem_of_mem_erase h)), Finset.insert_erase ha])
    simp [moBin, fresh, r] at ok ⊢
    simp [ok]
  · have ok := cont (z :: b :: r) (by simp [List.nodup_cons, zb, zr, br, rn]) (by
      simp [rs, Finset.erase_eq_of_notMem ha, Finset.insert_erase hb])
    simp [moBin, fresh, r] at ok ⊢
    simp [ok]
  · have ok := cont (z :: r) (List.nodup_cons.mpr ⟨zr,rn⟩) (by
      simp [rs, Finset.erase_eq_of_notMem ha, Finset.erase_eq_of_notMem hb])
    simp [moBin, fresh, r] at ok ⊢
    simp [ok]
end Mono

namespace ReadTree
def litWord (mask : Nat) (neg : Bool) (w : Nat) := if neg then mask ^^^ w else w
end ReadTree

namespace FreeWire
def norm (m w : Nat) := min w (m ^^^ w)
def lit (m : Nat) (p : Bool) (a : Nat) := ReadTree.litWord m p a
def word (m : Nat) (p q : Bool) (a b : Nat) := norm m (lit m p a &&& lit m q b)
def live (m g : Nat) : Nat → Finset Nat → Prop
  | 0,S => S={g} ∧ g≠0
  | k+1,S => ∃ (U : Finset Nat) (a b : Nat) (p q : Bool), S=insert a (insert b U) ∧
      a≠0 ∧ b≠0 ∧ a≠b ∧ word m p q a b ∉ S ∧ live m g k (insert (word m p q a b) U)
def build (m g : Nat) : Nat → Finset Nat → Prop
  | 0,S => g ∈ S
  | k+1,S => build m g k S ∨ ∃ a ∈ S, ∃ b ∈ S, ∃ p q, build m g k (insert (word m p q a b) S)
theorem normNot (m w : Nat) : norm m (m ^^^ w) = norm m w := by simp [norm,min_comm]
theorem normIdem (m w : Nat) : norm m (norm m w) = norm m w := by
  unfold norm
  rcases le_total w (m ^^^ w) with h | h
  · rw [min_eq_left h]
    exact min_eq_left h
  · rw [min_eq_right h]
    simpa [min_comm] using min_eq_right h
theorem normZero (m : Nat) : norm m 0=0 := by simp [norm]
theorem normMask (m : Nat) : norm m m=0 := by simp [norm]
theorem normLit (m w : Nat) (p : Bool) : norm m (lit m p w)=norm m w := by
  cases p
  · rfl
  · exact normNot m w
theorem maskedLit {m w : Nat} (mw : Masked m w) (p : Bool) : Masked m (lit m p w) := by
  cases p
  · exact mw
  · apply maskedGate (bank := [w]) (by simpa using mw)
    exact Or.inl ⟨w,Or.inr (Or.inr (by simp)),rfl⟩
theorem maskedNorm {m w : Nat} (mw : Masked m w) : Masked m (norm m w) := by
  unfold norm
  rcases le_total w (m ^^^ w) with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]; exact maskedLit mw true
theorem wordMasked {m a b : Nat} (_ma : Masked m a) (mb : Masked m b) (p q : Bool) :
    Masked m (word m p q a b) := by
  apply maskedNorm
  unfold Masked
  rw [Nat.and_assoc,show lit m q b &&& m = lit m q b from maskedLit mb q]
theorem wordComm (m a b : Nat) (p q : Bool) : word m p q a b = word m q p b a := by
  simp only [word,Nat.and_comm (lit m p a) (lit m q b)]
theorem zeroWord {m b : Nat} (mb : Masked m b) (cb : norm m b=b) (p q : Bool) :
    word m p q 0 b=0 ∨ word m p q 0 b=b := by
  cases p with
  | false => exact Or.inl (by simp [word,lit,ReadTree.litWord,normZero])
  | true =>
    right
    have h := maskedLit mb q
    change norm m ((m ^^^ 0) &&& lit m q b) = b
    rw [Nat.xor_zero,Nat.and_comm,show lit m q b &&& m = _ from h,normLit,cb]
theorem selfWord {m a : Nat} (ma : Masked m a) (ca : norm m a=a) (p q : Bool) :
    word m p q a a=0 ∨ word m p q a a=a := by
  by_cases eq : p=q
  · subst q; right; simp [word,normLit,ca]
  · left
    have h : lit m p a &&& lit m q a=0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hb := congrArg (fun v : Nat => v.testBit i) ma
      simp only [Nat.testBit_and] at hb
      cases p <;> cases q <;> cases hi : m.testBit i <;> cases ha : a.testBit i <;>
        simp_all [lit,ReadTree.litWord,Nat.testBit_and,Nat.testBit_xor]
    rw [word,h,normZero]
theorem buildMono {m g k : Nat} {S T : Finset Nat} (sub : S ⊆ T) (h : build m g k S) : build m g k T := by
  induction k generalizing S T with
  | zero => exact sub h
  | succ k ih =>
    rcases h with less | ⟨a,ha,b,hb,p,q,more⟩
    · exact Or.inl (ih sub less)
    · exact Or.inr ⟨a,sub ha,b,sub hb,p,q,ih (Finset.insert_subset_insert _ sub) more⟩
theorem compression {m g k : Nat} {S : Finset Nat} (pg : g≠0) (zero : 0 ∈ S)
    (clean : ∀ a ∈ S, Masked m a ∧ norm m a=a) (h : build m g k S) :
    ∃ j ≤ k, ∃ T ⊆ S, live m g j T := by
  induction k generalizing S with
  | zero => exact ⟨0,le_rfl,{g},Finset.singleton_subset_iff.mpr h,rfl,pg⟩
  | succ k ih =>
    rcases h with h | ⟨a,ha,b,hb,p,q,tail⟩
    · obtain ⟨j,hj,u,hu,run⟩ := ih zero clean h
      exact ⟨j,by omega,u,hu,run⟩
    let v := word m p q a b
    have ma := clean a ha
    have mb := clean b hb
    obtain ⟨j,hj,u,hu,run⟩ := ih (S := insert v S) (Finset.mem_insert_of_mem zero) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨wordMasked ma.1 mb.1 p q,normIdem ..⟩
      · exact clean x hx) tail
    by_cases ss : u ⊆ S
    · exact ⟨j,by omega,u,ss,run⟩
    have vu : v ∈ u := by
      by_contra hv
      exact ss (fun x hx => (Finset.mem_insert.mp (hu hx)).resolve_left (fun e => hv (e ▸ hx)))
    have vs : v ∉ S := fun hv => ss ((Finset.insert_eq_of_mem hv) ▸ hu)
    have pa : a≠0 := by
      rintro rfl
      rcases zeroWord mb.1 mb.2 p q with h|h
      · exact vs (by simpa only [v,h] using zero)
      · exact vs (by simpa only [v,h] using hb)
    have pb : b≠0 := by
      rintro rfl
      have e : v=word m q p 0 a := wordComm ..
      rcases zeroWord ma.1 ma.2 q p with h|h
      · exact vs ((e.trans h).symm ▸ zero)
      · exact vs ((e.trans h).symm ▸ ha)
    have ab : a≠b := by
      rintro rfl
      rcases selfWord ma.1 ma.2 p q with h|h
      · exact vs (by simpa only [v,h] using zero)
      · exact vs (by simpa only [v,h] using ha)
    let remain := u.erase v
    have sub : remain ⊆ S := by
      intro x hx
      have e := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (hu e.2)).resolve_left e.1
    have rt : live m g j (insert v remain) := by rwa [show insert v remain = u from Finset.insert_erase vu]
    have big := Finset.insert_subset ha (Finset.insert_subset hb sub)
    exact ⟨j+1,by omega,_,big,remain,a,b,p,q,rfl,pa,pb,ab,(fun hx => vs (big hx)),rt⟩
end FreeWire

namespace ReadTree
inductive Expr (mask : Nat) : Finset Nat → Nat → Prop
  | pin (a : Nat) : Expr mask {a} a
  | neg {A a} : Expr mask A a → Expr mask A (mask ^^^ a)
  | bin {A B a b} (d : Bool) : Disjoint A B → Expr mask A a → Expr mask B b →
      Expr mask (A ∪ B) (binWord d a b)
theorem substitute {S : Finset Nat} {mask w : Nat} (e : Expr mask S w) (keys : Nat → Finset Nat)
    (repl : ∀ x ∈ S, Expr mask (keys x) x)
    (dis : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (keys x) (keys y)) :
    Expr mask (S.biUnion keys) w := by
  induction e with
  | pin a => simpa using repl a (Finset.mem_singleton_self _)
  | neg h ih => exact Expr.neg (ih repl dis)
  | @bin A B a b d ab ea eb ia ib =>
    rw [Finset.union_biUnion]
    have cross : Disjoint (A.biUnion keys) (B.biUnion keys) := by
      apply Finset.disjoint_left.mpr
      intro z ha hb
      obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨y,hy,hh⟩ := Finset.mem_biUnion.mp hb
      have ne : x ≠ y := by rintro rfl; exact Finset.disjoint_left.mp ab hx hy
      exact Finset.disjoint_left.mp (dis x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy) ne) hz hh
    apply Expr.bin d cross
    · apply ia (fun x hx => repl x (Finset.mem_union_left _ hx))
      intro x hx y hy
      exact dis x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)
    · apply ib (fun x hx => repl x (Finset.mem_union_right _ hx))
      intro x hx y hy
      exact dis x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)
theorem splice {mask goal : Nat} {U V : Finset Nat} {v : Nat}
    (e : Expr mask (insert v U) goal) (f : Expr mask V v)
    (fresh : v ∉ U) (ds : Disjoint V U) : Expr mask (V ∪ U) goal := by
  let key (x : Nat) := if x = v then V else {x}
  have a : ∀ x ∈ insert v U, Expr mask (key x) x := by
    intro x _
    by_cases eq : x=v
    · simpa [key,eq] using f
    · simpa [key,eq] using Expr.pin (mask := mask) x
  have dis : ∀ x ∈ insert v U, ∀ y ∈ insert v U, x ≠ y → Disjoint (key x) (key y) := by
    intro x hx y hy xy
    by_cases xv : x=v <;> by_cases yv : y=v
    · exact False.elim (xy (xv.trans yv.symm))
    · simpa [key,xv,yv] using (Finset.disjoint_left.mp ds · ((Finset.mem_insert.mp hy).resolve_left yv) : y ∉ V)
    · simpa [key,xv,yv] using (Finset.disjoint_left.mp ds · ((Finset.mem_insert.mp hx).resolve_left xv) : x ∉ V)
    · simp [key,xv,yv,xy]
  have eqU : U.biUnion key = U := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨y,hy,hx⟩
      have yv : y ≠ v := by rintro rfl; exact fresh hy
      simp [key,yv] at hx
      exact hx.symm ▸ hy
    · intro hx
      refine ⟨x,hx,?_⟩
      have nx : x ≠ v := by rintro rfl; exact fresh hx
      simp [key,nx]
  have result := substitute e key a dis
  simpa [Finset.biUnion_insert,eqU,key] using result
theorem nonempty {mask v} {S : Finset Nat} (e : Expr mask S v) : S.Nonempty := by
  induction e with
  | pin a => simp
  | neg _ ih => exact ih
  | bin _ _ _ _ ih _ => exact ih.mono Finset.subset_union_left
set_option maxRecDepth 20000 in
theorem appendMono {m x g k q : Nat} {S : Finset Nat}
    (first : Mono.monoBuild m x k S) (next : Mono.monoBuild m g q (insert x S)) :
    Mono.monoBuild m g (k+q) S := by
  induction k generalizing S with
  | zero =>
    rw [Nat.zero_add]
    rwa [Finset.insert_eq_of_mem (show x∈S from first)] at next
  | succ k ih =>
    rw [Nat.succ_add]
    rcases first with less | ⟨a,ha,b,hb,d,more⟩
    · exact Or.inl (ih less next)
    · exact Or.inr ⟨a,ha,b,hb,d,ih more (Mono.monoPool (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) next)⟩
set_option maxRecDepth 20000 in
theorem exprMasked {m w : Nat} {S : Finset Nat} (e : Expr m S w)
    (hm : ∀ a ∈ S, Masked m a) : Masked m w := by
  induction e with
  | pin a => exact hm a (Finset.mem_singleton_self _)
  | @neg A a prev ih =>
    apply maskedGate (bank := [a]) (by simpa using ih hm)
    exact Or.inl ⟨a,Or.inr (Or.inr (by simp)),rfl⟩
  | @bin A B a b d dis ea eb ia ib =>
    have ma := ia (fun x hx => hm x (Finset.mem_union_left _ hx))
    have mb := ib (fun x hx => hm x (Finset.mem_union_right _ hx))
    apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
    exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by cases d <;> simp [binWord]⟩
set_option maxRecDepth 20000 in
theorem litBin {m a b : Nat} (ma : Masked m a) (mb : Masked m b) (d s : Bool) :
    litWord m s (binWord d a b) = binWord (d ^^ s) (litWord m s a) (litWord m s b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have am := congrArg (fun w : Nat => w.testBit i) ma
  have bm := congrArg (fun w : Nat => w.testBit i) mb
  simp only [Nat.testBit_and] at am bm
  cases s <;> cases d <;> cases hm : m.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;>
    simp_all [litWord,binWord,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
set_option maxRecDepth 20000 in
theorem polarity {m w : Nat} {S : Finset Nat} (e : Expr m S w)
    (hm : ∀ a ∈ S, Masked m a) (neg : Bool) :
    ∃ sg : Nat → Bool, Mono.monoBuild m (litWord m neg w) (S.card-1)
      (S.image (fun a => litWord m (sg a) a)) := by
  induction e generalizing neg with
  | pin a =>
    refine ⟨fun _ => neg,?_⟩
    simp only [Finset.card_singleton, Nat.sub_self, Finset.image_singleton,Mono.monoBuild,Finset.mem_singleton]
  | @neg A a prev ih =>
    obtain ⟨sg,h⟩ := ih hm (!neg)
    refine ⟨sg,?_⟩
    cases neg <;> simp [litWord] at h ⊢ <;> exact h
  | @bin A B a b d dis ea eb ia ib =>
    have am : ∀ x ∈ A, Masked m x := fun x hx => hm x (Finset.mem_union_left _ hx)
    have bm : ∀ x ∈ B, Masked m x := fun x hx => hm x (Finset.mem_union_right _ hx)
    obtain ⟨f,fa⟩ := ia am neg
    obtain ⟨g,gb⟩ := ib bm neg
    let sg (x : Nat) := if x ∈ A then f x else g x
    let roots := (A∪B).image (fun x => litWord m (sg x) x)
    let va := litWord m neg a
    let vb := litWord m neg b
    have asub : A.image (fun x => litWord m (f x) x) ⊆ roots := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨x,Finset.mem_union_left _ hx,by simp [sg,hx]⟩
    have bsub : B.image (fun x => litWord m (g x) x) ⊆ insert va roots := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      apply Finset.mem_insert_of_mem
      have out : x ∉ A := fun h => Finset.disjoint_left.mp dis h hx
      exact Finset.mem_image.mpr ⟨x,Finset.mem_union_right _ hx,by simp [sg,out]⟩
    have last : Mono.monoBuild m (binWord (d ^^ neg) va vb) 1 (insert vb (insert va roots)) :=
      Or.inr ⟨va,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),vb,Finset.mem_insert_self ..,d ^^ neg,Finset.mem_insert_self ..⟩
    have comb := appendMono (Mono.monoPool asub fa) (appendMono (Mono.monoPool bsub gb) last)
    have pa := (nonempty ea).card_pos
    have pb := (nonempty eb).card_pos
    have hcard := Finset.card_union_of_disjoint dis
    refine ⟨sg,?_⟩
    rw [litBin (exprMasked ea am) (exprMasked eb bm)]
    convert comb using 1 <;> omega
end ReadTree

namespace FreeWire
def restricted (m w : Nat) := norm m (w &&& m)
def pool (m : Nat) (S : Finset Nat) := insert 0 (S.image (restricted m))
set_option maxHeartbeats 1200000 in
theorem poolIns (m a : Nat) (U : Finset Nat) : pool m (insert a U) = insert (restricted m a) (pool m U) := by
  simp only [pool,Finset.image_insert,Finset.insert_comm 0 (restricted m a)]
set_option maxHeartbeats 1200000 in
theorem litOfNorm (m a : Nat) (sg : Bool) : ∃ p, lit m p (norm m a) = lit m sg a := by
  rcases le_total a (m ^^^ a) with h | h
  · exact ⟨sg,by rw [norm,min_eq_left h]⟩
  · refine ⟨!sg,?_⟩
    rw [norm,min_eq_right h]
    cases sg <;> simp [lit,ReadTree.litWord]
set_option maxHeartbeats 1200000 in
theorem binRecipe (m a b : Nat) (d : Bool) : ∃ p q,
    word m p q (restricted m a) (restricted m b) = restricted m (binWord d a b) := by
  obtain ⟨p,ep⟩ := litOfNorm m (a &&& m) d
  obtain ⟨q,eq⟩ := litOfNorm m (b &&& m) d
  refine ⟨p,q,?_⟩
  simp only [word,restricted,ep,eq,cofBinary]
  cases d with
  | false => rfl
  | true =>
    have dual := ReadTree.litBin (restrictWord m a) (restrictWord m b) true true
    change m ^^^ ((a &&& m) ||| (b &&& m)) = (m ^^^ (a &&& m)) &&& (m ^^^ (b &&& m)) at dual
    change norm m ((m ^^^ (a &&& m)) &&& (m ^^^ (b &&& m))) = norm m ((a &&& m) ||| (b &&& m))
    rw [← dual,normNot]
set_option maxHeartbeats 1200000 in
theorem restrictProject {mask goal k t : Nat} {S : Finset Nat}
    (run : LiveWord mask goal k t S) (m : Nat) (sm : mask &&& m = m) (proper : ¬maskedFlat m goal) :
    ∃ n, n + t + (flatSet m S).card ≤ k ∧ build m (restricted m goal) n (pool m S) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · have h : ¬goal &&& m = 0 ∧ ¬goal &&& m = m := not_or.mp proper
      simp [flatSet,h.1,h.2]
    · change restricted m goal ∈ pool m {goal}
      simp [pool]
  | @unary k t U a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nu : (mask ^^^ a) ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nu] at cap
    have ca := flLe m a U
    have eq : restricted m (mask ^^^ a) = restricted m a := by rw [restricted,cofNot sm,normNot]; rfl
    have bg : build m (restricted m goal) n (pool m (insert a U)) := by simpa only [poolIns,eq] using built
    have cov : (flatSet m (insert a U)).card ≤ (flatSet m U).card + (if maskedFlat m (mask ^^^ a) then 1 else 0) := by
      simpa only [flNot sm a] using ca
    exact ⟨n,by omega,bg⟩
  | @binary k t U a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nu : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + t + (flatSet m (insert v U)).card ≤ k at cap
    rw [flIns nu] at cap
    have ca := flLe m a (insert b U)
    have cb := flLe m b U
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have remaining : n + t + (flatSet m (insert a (insert b U))).card ≤ k+1 := by
        by_cases f : maskedFlat m a <;> by_cases g : maskedFlat m b <;>
          simp only [f,g,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth f g; simp only [vf,ite_true] at cap; omega | omega
      refine ⟨n,remaining,buildMono ?_ built⟩
      rw [poolIns,poolIns,poolIns]
      apply Finset.insert_subset _ ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      rcases simpleBin (d := d) simple with z | m' | x | y
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [restricted,z,normZero,pool]))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by simp [restricted,m',normMask,pool]))
      · exact Finset.mem_insert.mpr (Or.inl (congrArg (norm m) x))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (congrArg (norm m) y)))
    · have fa : ¬ maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬ maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      obtain ⟨p,q,eq⟩ := binRecipe m a b d
      refine ⟨n+1,by omega,Or.inr ⟨restricted m a,?_,restricted m b,?_,p,q,buildMono ?_ built⟩⟩
      · rw [poolIns]; exact Finset.mem_insert_self ..
      · rw [poolIns,poolIns]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      · rw [poolIns,poolIns,poolIns,eq]
        exact Finset.insert_subset_insert _ ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
set_option maxHeartbeats 1200000 in
theorem nonzeroOfLive {m g k S} (h : live m g k S) : ∀ a ∈ S, a≠0 := by
  induction k generalizing S with
  | zero =>
    rcases h with ⟨rfl,p⟩
    simpa using p
  | succ k ih =>
    rcases h with ⟨U,a,b,p,q,rfl,pa,pb,_,_,ht⟩
    simp only [Finset.forall_mem_insert]
    exact ⟨pa,pb,fun w hw => ih ht w (Finset.mem_insert_of_mem hw)⟩
set_option maxHeartbeats 1200000 in
theorem cutLive {mask goal k t : Nat} {S : Finset Nat}
    (run : LiveWord mask goal k t S) (m : Nat) (sm : mask &&& m=m)
    (proper : ¬ maskedFlat m goal) (nonzero : restricted m goal ≠ 0) :
    ∃ j, j+t+(flatSet m S).card ≤ k ∧ ∃ u ⊆ (S.image (restricted m)).erase 0, live m (restricted m goal) j u := by
  obtain ⟨n,h,pro⟩ := restrictProject run m sm proper
  have clean : ∀ a ∈ pool m S, Masked m a ∧ norm m a = a := by
    intro a ha
    obtain rfl | hs := Finset.mem_insert.mp ha
    · exact ⟨by simp [Masked],normZero m⟩
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨maskedNorm (restrictWord m w),normIdem ..⟩
  obtain ⟨j,hj,u,sub,run'⟩ := compression nonzero (by simp [pool]) clean pro
  refine ⟨j,by omega,u,?_,run'⟩
  intro w hw
  have ne := nonzeroOfLive run' w hw
  exact Finset.mem_erase.mpr ⟨ne,(Finset.mem_insert.mp (sub hw)).resolve_left ne⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem closeToken (t i m cap : Nat) (rs : List Nat)
    (check : 33554431 &&& m = m ∧ ¬maskedFlat m 16065763 ∧ restricted m 16065763 ≠ 0 ∧
      11 ≤ t + (flatSet m (rootWords full123883Raw i).toFinset).card + cap ∧
      (((rootWords full123883Raw i).toFinset.image (restricted m)).erase 0) ⊆ rs.toFinset)
    (floor : ∀ {j s}, j ≤ cap → s ⊆ rs.toFinset → ¬ live m (restricted m 16065763) j s)
    {k : Nat} (hk : k ≤ 11) : ¬ LiveWord 33554431 16065763 k t (rootWords full123883Raw i).toFinset := by
  intro run
  obtain ⟨sm,proper,nonzero,charge,supply⟩ := check
  obtain ⟨j,lim,u,sub,tail⟩ := cutLive run m sm proper nonzero
  exact floor (by omega) (sub.trans supply) tail
abbrev Cut := Nat × List Nat × Nat
def Scope (m g : Nat) (f : Cut) :=
  m &&& f.1 = f.1 ∧ ¬maskedFlat f.1 g ∧ restricted f.1 g ≠ 0 ∧
    ∀ {j S}, j ≤ f.2.2 → S ⊆ f.2.1.toFinset → ¬live f.1 (restricted f.1 g) j S
def cutFits (k t : Nat) (ws : List Nat) (f : Cut) :=
  decide (k ≤ f.2.2 + flatCount f.1 ws + t) &&
    ws.all (fun a => let w := restricted f.1 a; w == 0 || f.2.1.contains w)
theorem cutFitsFalse {m g k j t ws f} (ready : Scope m g f) (nd : ws.Nodup)
    (v : LiveWord m g j t ws.toFinset) (le : j≤k) : cutFits k t ws f=false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  simp only [cutFits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  obtain ⟨p,cap,u,sub,lv⟩ := cutLive v f.1 ready.1 ready.2.1 ready.2.2.1
  rw [← flatCountCard f.1 nd] at cap
  apply ready.2.2.2 (by have := ht.1; omega : p≤f.2.2) _ lv
  intro w hw
  obtain ⟨nz,im⟩ := Finset.mem_erase.mp (sub hw)
  obtain ⟨a,am,rfl⟩ := Finset.mem_image.mp im
  have hit := ht.2 a (List.mem_toFinset.mp am)
  rcases Bool.or_eq_true_iff.mp hit with zero|mem
  · exact False.elim (nz (beq_iff_eq.mp zero))
  · simpa using mem
def allow (cuts : List Cut) (k t : Nat) (ws : List Nat) := !(cuts.any (cutFits k t ws))
theorem allowLive {m g k j t ws fs} (ready : ∀ f∈fs, Scope m g f) (nd : ws.Nodup)
    (v : LiveWord m g j t ws.toFinset) (le : j≤k) : allow fs k t ws=true := by
  simp only [allow,Bool.not_eq_true',List.any_eq_false]
  intro a mem
  simp [cutFitsFalse (ready a mem) nd v le]
theorem liveWidth {m g : Nat} (k : Nat) {s : Finset Nat} (v : live m g k s) :
    s.card ≤ k+1 ∧ ∀ x∈s, x≠0 := by
  induction k generalizing s with
  | zero =>
    rcases v with ⟨rfl,ng⟩
    simpa using ng
  | succ k ih =>
    obtain ⟨u,a,b,p,q,rfl,pa,pb,ne,fresh,tail⟩ := v
    obtain ⟨le,proper⟩ := ih tail
    have zu : word m p q a b ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    rw [Finset.card_insert_of_notMem zu] at le
    have u1 := Finset.card_insert_le a (insert b u)
    have u2 := Finset.card_insert_le b u
    refine ⟨by omega,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact pa
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact pb
    exact proper x (Finset.mem_insert_of_mem hx)
theorem liveSame {m g i j : Nat} (k : Nat) {s : Finset Nat} (h : live m g k s)
    (hm : m.testBit i=m.testBit j) (agree : ∀ w∈s,w.testBit i=w.testBit j) : g.testBit i=g.testBit j := by
  induction k generalizing s with
  | zero =>
    rcases h with ⟨rfl,_⟩
    exact agree _ (Finset.mem_singleton_self _)
  | succ k ih =>
    obtain ⟨u,a,b,p,q,rfl,_,_,_,_,tail⟩ := h
    apply ih tail
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · have ha := agree a (Finset.mem_insert_self ..)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
      unfold word norm
      rw [Nat.min_def]
      split <;> cases p <;> cases q <;> simp only [lit,ReadTree.litWord,ite_true,ite_false,
        Bool.false_eq_true,Nat.testBit_xor,Nat.testBit_and,hm,ha,hb]
    · exact agree w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
theorem separated {m g : Nat} {k : Nat} {ws : List Nat} (gm : Masked m g)
    (v : live m g k ws.toFinset) : dagPartition false ws g (m ^^^ g) = true := by
  apply Bool.eq_true_of_not_eq_false
  intro h
  obtain ⟨i,j,hi,hj,eq⟩ := dagPartitionSound h
  have mi := positiveInMask gm hi
  have mj : m.testBit j = true ∧ g.testBit j=false := by
    rw [Nat.testBit_xor] at hj
    have implied := fun ht : g.testBit j = true => positiveInMask gm ht
    cases hm : m.testBit j <;> cases hg : g.testBit j <;> simp_all
  have same := liveSame k v (mi.trans mj.1.symm) (fun w hw => eq w (List.mem_toFinset.mp hw))
  simp [hi,mj.2] at same
def allSigns : List Bool := [false,true]
def freeMoves (m : Nat) (ws : List Nat) (go : List Nat → Bool) := ws.any fun a => ws.any fun b =>
  decide (a<b) && allSigns.any (fun p => allSigns.any fun q =>
    let z := word m p q a b
    Mono.moBin (z+1) ws a b z go)
set_option maxHeartbeats 2000000 in
theorem exprLit {m x : Nat} {S : Finset Nat} (e : ReadTree.Expr m S x) (s : Bool) :
    ReadTree.Expr m S (lit m s x) := by
  cases s
  · exact e
  · exact ReadTree.Expr.neg e
set_option maxHeartbeats 2000000 in
theorem exprNorm {m x : Nat} {S : Finset Nat} (e : ReadTree.Expr m S x) : ReadTree.Expr m S (norm m x) := by
  unfold norm; rcases le_total x (m ^^^ x) with h|h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]; exact ReadTree.Expr.neg e
set_option maxHeartbeats 2000000 in
theorem exprOfFree {m g k : Nat} {S : Finset Nat} (h : live m g k S) (tight : S.card = k+1) :
    ReadTree.Expr m S g := by
  induction k generalizing S with
  | zero => rcases h with ⟨rfl,_⟩; exact ReadTree.Expr.pin _
  | succ k ih =>
    rcases h with ⟨U,a,b,p,q,rfl,_,_,ab,fresh,tail⟩
    let v := word m p q a b
    have free : v ∉ U := fun hv => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))
    have sz := (liveWidth k tail).1
    change (insert v U).card ≤ k + 1 at sz
    rw [Finset.card_insert_of_notMem free] at sz
    have au : a ∉ insert b U := by
      intro pre; rw [Finset.insert_eq_of_mem pre] at tight; have := Finset.card_insert_le b U; omega
    have bu : b ∉ U := by
      intro pre; rw [Finset.insert_eq_of_mem pre] at tight; have := Finset.card_insert_le a U; omega
    rw [Finset.card_insert_of_notMem au,Finset.card_insert_of_notMem bu] at tight
    have rest := ih tail (by change (insert v U).card=k+1; rw [Finset.card_insert_of_notMem free]; omega)
    have dis : Disjoint ({a} : Finset Nat) {b} := by simpa using ab
    have noUse : Disjoint (({a} : Finset Nat) ∪ {b}) U := by
      simpa [Finset.disjoint_union_left] using And.intro (fun z => au (Finset.mem_insert_of_mem z) : a ∉ U) bu
    have gate := exprNorm (m := m) (ReadTree.Expr.bin false dis (exprLit (ReadTree.Expr.pin a) p) (exprLit (ReadTree.Expr.pin b) q))
    simpa [Finset.union_assoc] using ReadTree.splice rest gate free noUse
set_option maxHeartbeats 2000000 in
theorem monoOrder {m g k i j : Nat} {S : Finset Nat} (r : Mono.monoBuild m g k S)
    (good : ∀ w ∈ S, w.testBit i = true → w.testBit j = true) : g.testBit i = true → g.testBit j = true := by
  induction k generalizing S with
  | zero => exact good g r
  | succ k ih =>
    rcases r with prev | ⟨a,ha,b,hb,d,more⟩
    · exact ih prev good
    apply ih more
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|old
    · have ga := good a ha
      have gb := good b hb
      cases d <;> simp only [binWord,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
      · exact fun hh => ⟨ga hh.1,gb hh.2⟩
      · exact Or.imp ga gb
    · exact good x old
def onePol (m g : Nat) (ws : List Nat) (w : Nat) (sign : Bool) :=
  let z := lit m sign w
  dagPartition false (ws.erase w) (g &&& (m ^^^ z)) ((m ^^^ g) &&& z)
def unateCheck (m g : Nat) (ws : List Nat) : Bool :=
  ws.all (fun w => onePol m g ws w false || onePol m g ws w true)
set_option maxHeartbeats 2000000 in
theorem unateCheckSound {m g k : Nat} {ws : List Nat} (masked : ∀ w∈ws, Masked m w)
    (gm : Masked m g) (h : live m g k ws.toFinset) (tight : ws.toFinset.card=k+1) : unateCheck m g ws=true := by
  obtain ⟨sg,built⟩ := ReadTree.polarity (exprOfFree h tight) (fun w hw => masked w (List.mem_toFinset.mp hw)) false
  apply List.all_eq_true.mpr
  intro w hw
  have works : onePol m g ws w (sg w) = true := by
    apply Bool.eq_true_of_not_eq_false
    intro no
    obtain ⟨i,j,pi,nj,others⟩ := dagPartitionSound no
    rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_xor] at pi nj
    have mi := positiveInMask gm pi.1
    have mjn : m.testBit j = true ∧ g.testBit j = false := by
      have bit := nj.1
      have inn := fun z : g.testBit j=true => positiveInMask gm z
      cases x : m.testBit j <;> cases y : g.testBit j <;> simp_all
    have imp := monoOrder (i:=i) (j:=j) built
    change (∀ a ∈ ws.toFinset.image (fun x => lit m (sg x) x), a.testBit i=true → a.testBit j=true) →
      g.testBit i=true → g.testBit j=true at imp
    have yes := imp (fun a ha => by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      by_cases same : x=w
      · subst x
        exact fun _ => nj.2
      have eq : x.testBit i=x.testBit j := others x ((List.mem_erase_of_ne same).mpr (List.mem_toFinset.mp hx))
      cases sx : sg x <;> simp_all [lit,ReadTree.litWord,Nat.testBit_xor]) pi.1
    simp [mjn.2] at yes
  cases sign : sg w <;> simp [sign] at works <;> simp [works]
def polarOK (m g fuel : Nat) (ws : List Nat) : Bool :=
  if ws.length = fuel+1 ∧ ws.all (fun w => w &&& m == w) then unateCheck m g ws else true
set_option maxHeartbeats 2000000 in
theorem polarLive {m g fuel k : Nat} {ws : List Nat} (gm : Masked m g)
    (nd : ws.Nodup) (h : live m g k ws.toFinset) (cap : k≤fuel) : polarOK m g fuel ws = true := by
  unfold polarOK
  split
  next cond =>
    have width := (liveWidth k h).1
    have count := List.toFinset_card_of_nodup nd
    have sz := cond.1
    apply unateCheckSound _ gm h (by omega)
    exact fun w hw => beq_iff_eq.mp (List.all_eq_true.mp cond.2 w hw)
  next => rfl
end FreeWire

namespace Mono
def memoHash (k : Nat) (ws : List Nat) :=
  (ws.foldl (fun a b => a + ((b+37)*(b+7)*(b+19))) (k*1578365783)) % 4294967291
def same (a b : List Nat) := a.all (fun x => b.contains x) && b.all (fun x => a.contains x)
theorem same_spec {a b : List Nat} (h : same a b = true) : a.toFinset = b.toFinset := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
  ext x
  simpa only [List.mem_toFinset] using (Iff.intro (h.1 x) (h.2 x))
end Mono

namespace FreeWire
theorem liftMove {m g k : Nat} {ws : List Nat} (nd : ws.Nodup) (lv : live m g (k+1) ws.toFinset)
    {go : List Nat → Bool} (cont : ∀ {xs : List Nat}, xs.Nodup → live m g k xs.toFinset → go xs=true) :
    freeMoves m ws go = true := by
  obtain ⟨u,a,b,p,q,fs,_,_,ne,fresh,tail⟩ := lv
  let z := word m p q a b
  have pz : z≠0 := (liveWidth k tail).2 _ (Finset.mem_insert_self ..)
  have make (a' b' : Nat) (p' q' : Bool) (lt : a'<b') (hs : ws.toFinset=insert a' (insert b' u))
      (val : word m p' q' a' b'=z) : freeMoves m ws go = true := by
    have ma : a'∈ws := List.mem_toFinset.mp (by rw [hs]; simp)
    have mb : b'∈ws := List.mem_toFinset.mp (by rw [hs]; simp)
    apply List.any_eq_true.mpr
    refine ⟨a',ma,List.any_eq_true.mpr ⟨b',mb,Bool.and_eq_true_iff.mpr ⟨decide_eq_true lt,?_⟩⟩⟩
    have all (c : Bool) : c∈allSigns := by cases c <;> simp [allSigns]
    refine List.any_eq_true.mpr ⟨p',all _,List.any_eq_true.mpr ⟨q',all _,?_⟩⟩
    simp only [val]
    have absent : z ∉ ws := fun h => fresh (List.mem_toFinset.mpr h)
    apply Mono.moBin_pos nd (Nat.ne_of_lt lt) hs (Mono.moFresh_of ⟨pz,Nat.ne_of_lt (Nat.lt_succ_self _)⟩ absent) absent
    intro xs xn xe
    exact cont xn (xe ▸ tail)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact make a b p q lt fs rfl
  · exact make b a q p gt (fs.trans (Finset.insert_comm ..)) (by simp [z,word,Nat.and_comm])
abbrev Cache := Nat × List Nat
def unrun (m g : Nat) : Nat → List Nat → Bool
  | 0,ws => ws.contains g
  | k+1,ws => decide (ws.length≤k+2) && (ws.contains g ||
      (dagPartition false ws g (m ^^^ g) && polarOK m g (k+1) ws && freeMoves m ws (unrun m g k)))
set_option maxHeartbeats 2000000 in
theorem unrunSound {m g k fuel : Nat} {ws : List Nat} (gm : Masked m g)
    (nd : ws.Nodup) (lv : live m g k ws.toFinset) (hk : k≤fuel) : unrun m g fuel ws=true := by
  induction fuel generalizing k ws with
  | zero =>
    have eq : k=0 := by omega
    subst k
    exact List.contains_iff_mem.mpr (List.mem_toFinset.mp (lv.1 ▸ Finset.mem_singleton_self _))
  | succ f ih =>
    have sz := (liveWidth k lv).1
    rw [List.toFinset_card_of_nodup nd] at sz
    have bound : ws.length≤f+2 := by omega
    simp only [unrun,bound,decide_true,Bool.true_and]
    apply Bool.or_eq_true_iff.mpr
    cases k with
    | zero => exact Or.inl (List.contains_iff_mem.mpr (List.mem_toFinset.mp (lv.1 ▸ Finset.mem_singleton_self _)))
    | succ k =>
      refine Or.inr (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨separated gm lv,polarLive gm nd lv hk⟩,?_⟩)
      exact liftMove nd lv (fun xn xl => ih xn xl (by omega))
set_option maxHeartbeats 2000000 in
theorem unfloorCheck {m g cap : Nat} {roots : List Nat} (gm : Masked m g) (nd : roots.Nodup)
    (tested : ∀ i<2^roots.length, unrun m g cap (rootWords roots i)=false) :
    ∀ {j s}, j≤cap → s ⊆ roots.toFinset → ¬live m g j s := by
  intro j s le sub h
  obtain ⟨i,l,eq⟩ := rootToken roots s
  rw [Finset.inter_eq_right.mpr sub] at eq
  exact Bool.noConfusion ((unrunSound gm ((rootWordSublist roots i).nodup nd) (eq ▸ h) le).symm.trans (tested i l))
def scopeTest (m g : Nat) (f : Cut) :=
  let v := restricted f.1 g
  (m &&& f.1 == f.1) && !maskFlat f.1 g && (v != 0) && (v &&& f.1 == v) && decide f.2.1.Nodup &&
    treeBlock 0 (2^f.2.1.length) (fun i => !unrun f.1 v f.2.2 (rootWords f.2.1 i))
theorem scopeOfTest {m g f} (p : scopeTest m g f=true) : Scope m g f := by
  simp only [scopeTest,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',decide_eq_true_eq,
    bne_iff_ne] at p
  obtain ⟨⟨⟨⟨⟨sub,nonflat⟩,nz⟩,gm⟩,nd⟩,checked⟩ := p
  refine ⟨sub,?_,nz,unfloorCheck gm nd (fun i hi => ?_)⟩
  · simpa [maskFlat,maskedFlat] using nonflat
  · simpa only [Bool.not_eq_true'] using treeBlock_at checked (i:=i) (Nat.zero_le i) (by simpa using hi)
theorem allScopeOfTest {m g : Nat} {fs : List Cut} (p : fs.all (scopeTest m g)=true) :
    ∀ f∈fs, Scope m g f := fun f mem => scopeOfTest (List.all_eq_true.mp p f mem)
end FreeWire

namespace Grade
abbrev CF := Nat × List Nat × Nat
def fitsCut (fuel : Nat) (ws : List Nat) (f : CF) : Bool :=
  decide (fuel < f.2.2 + flatCount f.1 ws) &&
  ws.all (fun a => let x := a &&& f.1; x==0 || x==f.1 || f.2.1.contains x)
def Ready (m g mx : Nat) (fs : List CF) :=
  ∀ f∈fs, Floor f.1 f.2.1 (g &&& f.1) f.2.2 mx ∧ m &&& f.1=f.1 ∧ ¬maskedFlat f.1 g
def allow (mx : Nat) (fs : List CF) (_ : List (List Nat)) (fuel t : Nat) (ws : List Nat) : Bool :=
  decide (mx<t) || !(fs.any (fitsCut fuel ws))
theorem fitsFalse {m g k t mx j f ws} (floor : Floor f.1 f.2.1 (g &&& f.1) f.2.2 mx)
    (sub : m &&& f.1=f.1) (proper : ¬ maskedFlat f.1 g) (grade : t≤mx) (nd : ws.Nodup)
    (live : LiveWord m g j t ws.toFinset) (cap : j≤k) : fitsCut k ws f = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  simp only [fitsCut,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
  obtain ⟨n,cn,prog⟩ := projected live f.1 sub proper
  have ss : projectedStock f.1 ws.toFinset ⊆ insert 0 (insert f.1 f.2.1.toFinset) := by
    intro w hw
    simp only [projectedStock,visibleWords,Finset.mem_insert,Finset.mem_image,List.mem_toFinset] at hw ⊢
    rcases hw with rfl|rfl|⟨a,ha,rfl⟩
    · simp
    · simp
    · simpa only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,or_assoc] using yes.2 a ha
  have lb := floor n t grade (monotone ss le_rfl prog)
  have count := flatCountCard f.1 nd
  omega
theorem allowed {m g k t mx j fs ws} (ready : Ready m g mx fs)
    (trail) (nd : ws.Nodup) (live : LiveWord m g j t ws.toFinset) (cap : j≤k) :
    allow mx fs trail k t ws = true := by
  by_cases ht : t≤mx
  · have ok : fs.any (fitsCut k ws)=false := by
      apply List.any_eq_false.mpr
      intro f hf
      have h := ready f hf
      exact Bool.eq_false_iff.mp (fitsFalse h.1 h.2.1 h.2.2 ht nd live cap)
    simp [allow,ok]
  · simp [allow,show mx<t by omega]
end Grade

namespace CheapGrade
def available (ps : List Nat) (z : Nat) : Bool :=
  ps.any (fun a => ps.any (fun b => z == (a &&& b) || z == (a ||| b)))
theorem made {ps : List Nat} {z} (ok : available ps z=true) :
    ∃ a∈ps, ∃ b∈ps, ∃ d : Bool, z=binWord d a b := by
  obtain ⟨a,ha,ex⟩ := List.any_eq_true.mp ok
  obtain ⟨b,hb,bin⟩ := List.any_eq_true.mp ex
  refine ⟨a,ha,b,hb,?_⟩
  rcases Bool.or_eq_true_iff.mp bin with eq|eq
  · exact ⟨false,beq_iff_eq.mp eq⟩
  · exact ⟨true,beq_iff_eq.mp eq⟩
theorem pay {m g n t : Nat} (extra : List Nat) {S : Finset Nat}
    (created : ∀ w∈extra, ∃ a∈S, ∃ b∈S, ∃ d, w=binWord d a b)
    (built : Grade.build m g n t (S ∪ extra.toFinset)) : Grade.build m g (n+extra.length) t S := by
  induction extra generalizing S with
  | nil => simpa using built
  | cons w tail ih =>
    obtain ⟨a,ha,b,hb,d,eq⟩ := created w (by simp)
    change Grade.build m g ((n+tail.length)+1) t S
    refine Or.inr (Or.inr ⟨a,ha,b,hb,d,?_⟩)
    rw [←eq]
    apply ih
    · intro x hx
      obtain ⟨l,hl,r,hr,q,v⟩ := created x (List.mem_cons_of_mem _ hx)
      exact ⟨l,Finset.mem_insert_of_mem hl,r,Finset.mem_insert_of_mem hr,q,v⟩
    · simpa only [List.toFinset_cons,Finset.union_insert,Finset.insert_union] using built
structure Bound where
  mask : Nat
  pins : List Nat
  lower : Nat
  cheap : List Nat
def extra (f : Bound) (ws : List Nat) :=
  ((ws.map (fun a => a &&& f.mask)).filter (fun w => w != 0 && w != f.mask && !f.pins.contains w)).eraseDups
def closes (k : Nat) (ws : List Nat) (f : Bound) : Bool :=
  let limit := f.lower + flatCount f.mask ws
  decide (k<limit) && (let e := extra f ws; decide (k+e.length<limit) && e.all f.cheap.contains)
def Ready (m g mx : Nat) (facts : List Bound) :=
  ∀ f∈facts, Grade.Floor f.mask f.pins (g &&& f.mask) f.lower mx ∧ m &&& f.mask=f.mask ∧
    ¬maskedFlat f.mask g ∧ f.cheap.all (available f.pins)=true
def allow (mx : Nat) (facts : List Bound) (k t : Nat) (ws : List Nat) :=
  decide (mx<t) || !(facts.any (closes k ws))
theorem closedFalse {m g mx k t j ws} {f : Bound}
    (floor : Grade.Floor f.mask f.pins (g &&& f.mask) f.lower mx) (sub : m &&& f.mask=f.mask)
    (pg : ¬maskedFlat f.mask g) (pre : f.cheap.all (available f.pins)=true) (grade : t≤mx)
    (nd : ws.Nodup) (lv : LiveWord m g j t ws.toFinset) (cap : j≤k) : closes k ws f=false := by
  apply Bool.eq_false_iff.mpr
  intro b
  simp only [closes,Bool.and_eq_true,decide_eq_true_eq] at b
  obtain ⟨n,cn,prog⟩ := Grade.projected lv f.mask sub pg
  let S := insert 0 (insert f.mask f.pins.toFinset)
  have support : projectedStock f.mask ws.toFinset ⊆ S ∪ (extra f ws).toFinset := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hz | hm
    · exact Finset.mem_union_left _ (hz ▸ Finset.mem_insert_self ..)
    rcases Finset.mem_insert.mp hm with hn | hr
    · exact Finset.mem_union_left _ (hn ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    obtain ⟨a,ha,ax⟩ := Finset.mem_image.mp hr
    by_cases present : w∈S
    · exact Finset.mem_union_left _ present
    apply Finset.mem_union_right
    apply List.mem_toFinset.mpr
    have n0 : w≠0 := fun h => present (h ▸ Finset.mem_insert_self ..)
    have nm : w≠f.mask := fun h => present (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have np : w∉f.pins := fun h => present (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)))
    have mem : w∈ws.map (fun a => a &&& f.mask) := List.mem_map.mpr ⟨a,List.mem_toFinset.mp ha,ax⟩
    simpa [extra,n0,nm,np] using mem
  have each (w) (hw : w∈extra f ws) : ∃ a∈S, ∃ b∈S, ∃ d, w=binWord d a b := by
    have hit : w∈f.cheap := List.contains_iff_mem.mp (List.all_eq_true.mp b.2.2 w hw)
    obtain ⟨a,ha,c,hc,d,eq⟩ := made (List.all_eq_true.mp pre w hit)
    exact ⟨a,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha)),
      c,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hc)),d,eq⟩
  have est := floor (n+(extra f ws).length) t grade (pay _ each (Grade.monotone support le_rfl prog))
  have count := flatCountCard f.mask nd
  omega
theorem allowed {m g mx k t j ws facts} (ready : Ready m g mx facts) (nd : ws.Nodup)
    (v : LiveWord m g j t ws.toFinset) (cap : j≤k) : allow mx facts k t ws=true := by
  by_cases h : t≤mx
  · have fail : facts.any (closes k ws)=false := by
      apply List.any_eq_false.mpr
      intro f hf
      have ok := ready f hf
      exact fun eq => Bool.noConfusion ((closedFalse ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 h nd v cap).symm.trans eq)
    simp [allow,fail]
  · simp [allow,show mx<t by omega]
end CheapGrade

namespace CutFast
def spread12 (d x : Nat) : Nat :=
  let a := PackedRect.orSL x d
  let b := PackedRect.orSL a (2*d)
  let c := PackedRect.orSL b (4*d)
  PackedRect.orSL c (4*d)
private theorem spreadStep (x d len sz y : Nat) (hs : sz ≤ len)
    (h : ∀ j, y.testBit j = true ↔ ∃ k < len, k*d ≤ j ∧ x.testBit (j-k*d) = true) :
    ∀ j, (PackedRect.orSL y (sz*d)).testBit j = true ↔
      ∃ k < len+sz, k*d ≤ j ∧ x.testBit (j-k*d) = true := by
  intro j
  rw [PackedRect.orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,h,h]
  constructor
  · rintro (⟨k,hk,l,b⟩ | ⟨l,k,hk,lv,b⟩)
    · exact ⟨k,by omega,l,b⟩
    · refine ⟨k+sz,by omega,?_,?_⟩
      · rw [Nat.add_mul]
        omega
      · simpa only [Nat.add_mul,show j-(k*d+sz*d) = j-sz*d-k*d by omega] using b
  · rintro ⟨k,hk,l,b⟩
    by_cases small : k<len
    · exact Or.inl ⟨k,small,l,b⟩
    · have kr : k-sz+sz=k := by omega
      have dk : (k-sz)*d+sz*d=k*d := by rw [← Nat.add_mul,kr]
      exact Or.inr ⟨by omega,k-sz,by omega,by omega,by simpa only [show j-sz*d-(k-sz)*d = j-k*d by omega]⟩
theorem spreadAt (x d q : Nat) : (spread12 d x).testBit q = true ↔
    ∃ k < 12, k*d ≤ q ∧ x.testBit (q-k*d) = true := by
  have base : ∀ j, x.testBit j = true ↔ ∃ k < 1, k*d ≤ j ∧ x.testBit (j-k*d) = true := by simp
  have a := spreadStep x d 1 1 x (by decide) base
  simp only [one_mul] at a
  have b := spreadStep x d 2 2 _ (by decide) a
  have c := spreadStep x d 4 4 _ (by decide) b
  exact spreadStep x d 8 4 _ (by decide) c q
def rPlane (w : Nat) := spread12 1 (w &&& PackedRect.rowM)
def cPlane (w : Nat) := spread12 12 ((w >>> 156) &&& 4095)
def sepPlane (w : Nat) := rPlane w ^^^ cPlane w
theorem rPlaneAt (w p n : Nat) (hp : p<12) (hn : n<12) :
    (rPlane w).testBit (12*p+n) = w.testBit (12*p) := by
  apply Bool.eq_iff_iff.mpr
  rw [rPlane,spreadAt]
  simp only [Nat.mul_one,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · rintro ⟨k,hk,hl,wb,rb⟩
    have mod := (PackedRect.rowM_tb _ rb).2
    have eq : k=n := by omega
    simpa only [eq,Nat.add_sub_cancel] using wb
  · intro wb
    have row : ∀ i : Fin 12, PackedRect.rowM.testBit (12*i.val) = true := by decide +kernel
    exact ⟨n,hn,by omega,by simpa using wb,by simpa using row ⟨p,hp⟩⟩
theorem cPlaneAt (w p n : Nat) (hp : p<12) (hn : n<12) :
    (cPlane w).testBit (12*p+n) = w.testBit (156+n) := by
  apply Bool.eq_iff_iff.mpr
  rw [cPlane,spreadAt]
  simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,PackedRect.tb4095,decide_eq_true_eq]
  constructor
  · rintro ⟨k,hk,hl,wb,m⟩
    simpa only [show 12*p+n-k*12=n by omega] using wb
  · intro wb
    exact ⟨p,hp,by omega,by simpa only [show 12*p+n-p*12=n by omega] using wb,by omega⟩
theorem sepPlaneBit (w p n : Nat) (hp : p<12) (hn : n<12) (sg : Bool)
    (pw : w.testBit (12*p) = sg) (nw : w.testBit (156+n) = !sg) :
    (sepPlane w).testBit (12*p+n) = true := by
  rw [sepPlane,Nat.testBit_xor,rPlaneAt _ _ _ hp hn,cPlaneAt _ _ _ hp hn,pw,nw]
  cases sg <;> rfl
end CutFast

namespace TightRect
abbrev E (mask goal : Nat) := {p : Nat // mask.testBit p = true ∧ goal.testBit p = true}
abbrev N (mask goal : Nat) := {p : Nat // mask.testBit p = true ∧ goal.testBit p = false}
def Rect {α β : Type} (f : α → β → Nat) :=
  ∀ p n p' n', f p n = f p' n' → f p n' = f p n
def SPart (mask goal : Nat) (s : Finset Nat) : Prop :=
  ∃ (fr : E mask goal → N mask goal → Nat) (pol : Nat → Bool),
    (∀ p n, fr p n ∈ s ∧ (fr p n).testBit p.val = pol (fr p n) ∧
      (fr p n).testBit n.val = !(pol (fr p n))) ∧ Rect fr
set_option maxHeartbeats 1000000 in
theorem unaryRect {α β : Type} {f : α → β → Nat} (rf : Rect f) {w a : Nat}
    (free : ∀ p n, f p n ≠ a) : Rect (fun p n => if f p n = w then a else f p n) := by
  intro p n q m hh
  have dec (x : Nat) (hx : x ≠ a) : (if (if x = w then a else x) = a then w else (if x = w then a else x)) = x := by
    by_cases e : x = w <;> simp_all
  have orig := congrArg (fun v => if v = a then w else v) hh
  change (if (if _ then _ else _) = a then _ else _) = (if (if _ then _ else _) = a then _ else _) at orig
  rw [dec _ (free p n), dec _ (free q m)] at orig
  simp only [rf p n q m orig]
set_option maxHeartbeats 1000000 in
theorem branchRect {α β : Type} {f : α → β → Nat} (rf : Rect f) {a b w : Nat}
    (free : ∀ p n, f p n ≠ a ∧ f p n ≠ b) (ab : a ≠ b)
    {c : α → β → Bool} (cRect : ∀ p n q m, c p n = c q m → c p m = c p n) :
    Rect (fun p n => if f p n = w then (if c p n then a else b) else f p n) := by
  intro p n q m hh
  have dec (x : Nat) (c : Bool) (h1 : x ≠ a ∧ x ≠ b) :
      (if (if x = w then (if c then a else b) else x) ∈ [a,b] then w else
        (if x = w then (if c then a else b) else x)) = x := by
    by_cases e : x = w <;> cases c <;> simp_all
  have orig := congrArg (fun v => if v ∈ [a,b] then w else v) hh
  change (if (if _ then _ else _) ∈ [a,b] then _ else _) = (if (if _ then _ else _) ∈ [a,b] then _ else _) at orig
  rw [dec _ _ (free p n), dec _ _ (free q m)] at orig
  change (if _ then _ else _) = (if _ then _ else _)
  rw [rf p n q m orig]
  by_cases hw : f p n = w
  · have hw' := orig.symm.trans hw
    change (if _ then _ else _) = (if _ then _ else _) at hh
    simp only [hw, hw', ite_true] at hh
    have hc : c p n = c q m := by cases hp : c p n <;> cases hq : c q m <;> simp_all
    rw [cRect p n q m hc]
  · simp [hw]
def split (op sg : Bool) (a p n : Nat) :=
  if op = sg then a.testBit p == sg else a.testBit n == !sg
set_option maxHeartbeats 1000000 in
theorem splitBit {op sg : Bool} {a b p n : Nat}
    (hp : (binWord op a b).testBit p = sg)
    (hn : (binWord op a b).testBit n = !sg) :
    let selected := if split op sg a p n then a else b
    selected.testBit p = sg ∧ selected.testBit n = !sg := by
  cases op <;> cases sg <;> cases h : a.testBit p <;> cases j : a.testBit n <;>
    cases k : b.testBit p <;> cases l : b.testBit n <;>
      simp_all [binWord,split,Nat.testBit_and,Nat.testBit_or]
set_option maxHeartbeats 1000000 in
theorem signedKW {mask goal k t : Nat} {s : Finset Nat} (h : LiveWord mask goal k t s) :
    s.card + t = k+1 → SPart mask goal s := by
  induction h using LiveWord.ind with
  | stop =>
    intro _
    exact ⟨fun _ _ => goal, fun _ => true, fun p n => ⟨by simp,p.property.2,n.property.2⟩,
      fun _ _ _ _ _ => rfl⟩
  | @unary k t U a ha fresh tail ih =>
    intro tight
    let w := mask ^^^ a
    have wu : w ∉ U := fun hm => fresh (Finset.mem_insert_of_mem hm)
    have wa : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have size := (liveWordSize tail).2
    change (insert w U).card + t ≤ k+1 at size
    rw [Finset.card_insert_of_notMem wu] at size
    have au : a ∉ U := by intro hem; rw [Finset.insert_eq_of_mem hem] at tight; omega
    rw [Finset.card_insert_of_notMem au] at tight
    obtain ⟨f,pol,hf,rf⟩ := ih (by change (insert w U).card +t = k+1; rw [Finset.card_insert_of_notMem wu]; omega)
    have free (p n) : f p n ≠ a := by
      intro eq
      have := (hf p n).1
      rw [eq] at this
      change a ∈ insert w U at this
      exact (Finset.mem_insert.mp this).elim (fun e => wa e.symm) au
    refine ⟨fun p n => if f p n = w then a else f p n, fun j => if j=a then !(pol w) else pol j, ?_, unaryRect rf free⟩
    intro p n
    obtain ⟨inc,plus,neg⟩ := hf p n
    by_cases eq : f p n = w
    · rw [eq] at plus neg
      simp only [eq, ite_true]
      exact ⟨Finset.mem_insert_self .., lcFlipOrient p.property.1 plus, by simpa using lcFlipOrient n.property.1 neg⟩
    · simp only [eq, ite_false,free p n]
      exact ⟨Finset.mem_insert_of_mem ((Finset.mem_insert.mp inc).resolve_left eq),plus,neg⟩
  | @binary k t U a b op pa pb ab fresh tail ih =>
    intro tight
    let w := binWord op a b
    have wu : w ∉ U := fun oh => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem oh))
    have wa : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wb : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have size := (liveWordSize tail).2
    change (insert w U).card +t ≤ k+1 at size
    rw [Finset.card_insert_of_notMem wu] at size
    have au : a ∉ U := by
      intro inU
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem inU : a ∈ insert b U)] at tight
      have := Finset.card_insert_le b U
      omega
    have bu : b ∉ U := by
      intro inU
      rw [Finset.insert_eq_of_mem inU] at tight
      have := Finset.card_insert_le a U
      omega
    rw [Finset.card_insert_of_notMem (by simp [ab,au] : a ∉ insert b U),Finset.card_insert_of_notMem bu] at tight
    obtain ⟨f,pol,hf,rf⟩ := ih (by change (insert w U).card+t = k+1; rw [Finset.card_insert_of_notMem wu]; omega)
    have free (p n) : f p n ≠ a ∧ f p n ≠ b := by
      have inc := (hf p n).1
      change f p n ∈ insert w U at inc
      constructor
      · intro eq
        rw [eq] at inc
        exact (Finset.mem_insert.mp inc).elim (fun e => wa e.symm) au
      · intro eq
        rw [eq] at inc
        exact (Finset.mem_insert.mp inc).elim (fun e => wb e.symm) bu
    let c := fun (p:E mask goal) (n:N mask goal) => split op (pol w) a p.val n.val
    have cr : ∀ p n q m, c p n = c q m → c p m = c p n := by
      intro p n q m eq
      by_cases same : op = pol w
      · simp [c,split,same]
      · simpa [c,split,same] using eq.symm
    refine ⟨fun p n => if f p n = w then (if c p n then a else b) else f p n,
      fun j => if j = a ∨ j = b then pol w else pol j, ?_, branchRect rf free ab cr⟩
    intro p n
    obtain ⟨inc,hp,hn⟩ := hf p n
    by_cases eq : f p n = w
    · rw [eq] at hp hn
      have z := splitBit hp hn
      change (if c p n then a else b).testBit p.val = pol w ∧
        (if c p n then a else b).testBit n.val = !(pol w) at z
      cases choice : c p n
      · simp only [eq,ite_true,choice,Bool.false_eq_true,ite_false,or_true,Finset.mem_insert] at z ⊢
        exact ⟨Or.inr (Or.inl trivial),z⟩
      · simp only [eq,ite_true,choice,true_or,Finset.mem_insert] at z ⊢
        exact ⟨trivial,z⟩
    · simp only [eq,ite_false,(free p n).1,(free p n).2,or_self]
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp inc).resolve_left eq)),hp,hn⟩
end TightRect

namespace CutFast
private theorem rectChecker {ws : List Nat} (nd : ws.Nodup) (chart : Nat → Nat)
    (label : Nat → Nat → Nat) (labelMem : ∀ p n, p<12 → n<12 → label p n ∈ ws.toFinset)
    (rectangle : ∀ p n q m, p<12 → n<12 → q<12 → m<12 →
      label p n = label q m → label p m = label p n)
    (available : ∀ p n, p<12 → n<12 → (chart (label p n)).testBit (12*p+n) = true) :
    PackedRect.avOK1 (ws.map chart) = true := by
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    chart w)
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b) % 12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ hp hn hp' hn' (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := labelMem (q/12) (q % 12) (by omega) (by omega)
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have bit := available (q/12) (q % 12) hp hn
      rwa [same,Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [List.map_map,Function.comp_def,part] using hw
def dirPlane (w : Nat) := rPlane w &&& (cPlane w ^^^ PackedRect.full)
theorem dirPlaneBit (w p n : Nat) (hp : p<12) (hn : n<12)
    (pw : w.testBit (12*p) = true) (nw : w.testBit (156+n) = false) :
    (dirPlane w).testBit (12*p+n) = true := by
  rw [dirPlane,Nat.testBit_and,Nat.testBit_xor,rPlaneAt _ _ _ hp hn,cPlaneAt _ _ _ hp hn,pw,nw,PackedRect.full_tb]
  simp [show 12*p+n < 144 by omega]
def planeOK (fuel t : Nat) (ws : List Nat) : Bool :=
  if ws.length+t = fuel+1 then PackedRect.avOK1 (ws.map (if t=0 then dirPlane else sepPlane))
  else true
theorem planeLive {k t fuel : Nat} {ws : List Nat} (nd : ws.Nodup)
    (live : LiveWord (lcMask 156) (lcGoal 156) k t ws.toFinset) (cap : k ≤ fuel) :
    planeOK fuel t ws = true := by
  unfold planeOK
  split
  next sz =>
    have hs := (liveWordSize live).2
    have sc : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    have tight : ws.toFinset.card+t = k+1 := by omega
    by_cases ht : t = 0
    · subst t
      simp only [ite_true]
      obtain ⟨f,m,r⟩ := kwFromLive live (by omega)
      let pp (p : Nat) (hp : p<12) : (lcGoal 156).testBit (12*p) = true := by rw [lcGoal_bit]; simp [show 12*p<156 by omega]
      let nn (n : Nat) : (lcGoal 156).testBit (156+n) = false := by rw [lcGoal_bit]; simp
      apply rectChecker nd dirPlane (fun p n => f (12*p) (156+n))
      · exact fun p n hp _ => (m _ _ (pp p hp) (nn n)).1
      · exact fun p n q v hp hn hq hv => r _ _ _ _ (pp p hp) (pp q hq) (nn n) (nn v)
      · intro p n hp hn
        exact dirPlaneBit _ p n hp hn (m _ _ (pp p hp) (nn n)).2.1 (m _ _ (pp p hp) (nn n)).2.2
    · simp only [ht,ite_false]
      obtain ⟨f,pol,m,r⟩ := TightRect.signedKW live tight
      let pp (p : Nat) : TightRect.E (lcMask 156) (lcGoal 156) := ⟨12*(p % 12), by
        rw [lcMask_bit,lcGoal_bit]; exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩⟩
      let nn (n : Nat) : TightRect.N (lcMask 156) (lcGoal 156) := ⟨156+n % 12,by
        rw [lcMask_bit,lcGoal_bit]; exact ⟨decide_eq_true (by omega),decide_eq_false (by omega)⟩⟩
      apply rectChecker nd sepPlane (fun p n => f (pp p) (nn n))
      · exact fun p n _ _ => (m _ _).1
      · exact fun p n q v _ _ _ _ => r _ _ _ _
      · intro p n hp hn
        have bits := (m (pp p) (nn n)).2
        apply sepPlaneBit _ _ _ hp hn (pol _)
        · simpa only [pp,nn,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hn] using bits.1
        · simpa only [pp,nn,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hn] using bits.2
  next => rfl
def shlOr (x d : Nat) := lcForce x (fun v => v ||| (v <<< d))
def shrOr (x d : Nat) := lcForce x (fun v => v ||| (v >>> d))
def forcedSpread (d x : Nat) : Nat := shlOr (shlOr (shlOr (shlOr x d) (2*d)) (4*d)) (4*d)
def forcedChart (t w : Nat) := lcForce (forcedSpread 1 (w &&& PackedRect.rowM)) fun r =>
  lcForce (forcedSpread 12 ((w >>> 156) &&& 4095)) fun c =>
    if t = 0 then r &&& (c ^^^ PackedRect.full) else r ^^^ c
def fastHull (p : Nat) : Nat := lcForce (p &&& PackedRect.full) fun s =>
  lcForce ((shrOr (shrOr (shrOr (shrOr s 6) 3) 1) 1) &&& PackedRect.rowM) fun r =>
  lcForce ((shrOr (shrOr (shrOr (shrOr s 96) 48) 24) 12) &&& 4095) fun c =>
    (shlOr (shlOr (shlOr (shlOr r 6) 3) 1) 1) &&& (shlOr (shlOr (shlOr (shlOr c 96) 48) 24) 12)
theorem fastHull_eq (p : Nat) : fastHull p = PackedRect.hull p := by
  simp only [fastHull,lcForceEq,shlOr,shrOr,PackedRect.hull,PackedRect.hullC,
    PackedRect.rowsOf,PackedRect.colsOf,PackedRect.orSL,PackedRect.orS]
  rfl
def fastTw : List Nat → Nat → Nat → Nat
  | [], _, twice => twice
  | a::ls, once, twice => lcForce a (fun w =>
    lcForce (once ||| w) fun u => lcForce (twice ||| (once &&& w)) (fastTw ls u))
theorem fastTw_eq (xs : List Nat) (o t : Nat) : fastTw xs o t = PackedRect.tw xs o t := by
  induction xs generalizing o t with
  | nil => rfl
  | cons a ls ih => simp only [fastTw,lcForceEq,PackedRect.tw]; apply ih
def fastHulls (t : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | a :: ls, acc => lcForce a fun w => lcForce (fastHull (w &&& (t ^^^ PackedRect.full))) fun h =>
    ((h &&& w) == h) && ((acc &&& h) == 0 && lcForce (acc ||| h) (fastHulls t ls))
theorem fastHulls_eq (xs : List Nat) (t a : Nat) : fastHulls t xs a = PackedRect.hullsOK t xs a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [fastHulls,lcForceEq,fastHull_eq,PackedRect.hullsOK,PackedRect.priv,ih]; rfl
def forcedOK (k t : Nat) (ws : List Nat) : Bool :=
  if ws.length+t = k+1 then
    let xs := ws.map (forcedChart t)
    lcForce (fastTw xs 0 0) (fun r => fastHulls r xs 0)
  else true
theorem forcedOK_eq (k t : Nat) (ws : List Nat) : forcedOK k t ws = planeOK k t ws := by
  simp only [forcedOK,planeOK,lcForceEq,PackedRect.avOK1,fastTw_eq,fastHulls_eq]
  have h : forcedChart t = (if t=0 then dirPlane else sepPlane) := by
    funext w
    simp only [forcedChart,lcForceEq,forcedSpread,shlOr]
    split <;> rfl
  rw [h]
theorem forcedOKLive {k t fuel : Nat} {ws : List Nat} (nd : ws.Nodup)
    (live : LiveWord (lcMask 156) (lcGoal 156) k t ws.toFinset) (cap : k ≤ fuel) :
    forcedOK fuel t ws = true := by
  rw [forcedOK_eq]
  exact planeLive nd live cap
end CutFast

namespace SignedMemo
abbrev State := Nat × Nat × List Nat
def hash (k t : Nat) (ws : List Nat) :=
  (ws.foldl (fun a b => a+((b+37)*(b+7)*(b+19))) ((k*11+t)*1578365783)) % 4294967291
def lookup (bank : Nat → State) (place : Nat → Nat) (size k t : Nat) (ws : List Nat) :=
  let i := place (hash k t ws)
  decide (i<size) && (bank i).1 == k && (bank i).2.1 == t && Mono.same ws (bank i).2.2
def agrees (k t : Nat) (ws : List Nat) :=
  decide (ws.length+t ≤ k+1) && decide (t ≤ k) && (lcCov 156 t ws == lcGoal 156)
def polar (k t : Nat) (ws : List Nat) :=
  decide (k+1≠ws.length+t) || ((decide (t=0) || lcUnate 156 ws) && CutFast.forcedOK k t ws)
def passes (bank : Nat → State) (place : Nat → Nat) (size k t : Nat) (ws : List Nat) :=
  !agrees k t ws || lookup bank place size k t ws || !polar k t ws
theorem passSound {bank place size k t ws} (nd : ws.Nodup)
    (ref : ∀ i<size, (bank i).1=k → (bank i).2.1=t → ∀ j≤k, ¬LiveWord (lcMask 156) (lcGoal 156) j t (bank i).2.2.toFinset)
    (pass : passes bank place size k t ws = true) :
    ∀ j≤k, ¬LiveWord (lcMask 156) (lcGoal 156) j t ws.toFinset := by
  intro j hj lv
  have b := liveWordSize lv
  have cd : ws.toFinset.card=ws.length := List.toFinset_card_of_nodup nd
  have ag : agrees k t ws = true := by
    simp only [agrees,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨by omega,by omega⟩,lcCov_live lv⟩
  have po : polar k t ws = true := by
    by_cases eq : k+1=ws.length+t
    · have tt := lcUnateSound nd lv (by omega)
      simp [polar,eq,tt,CutFast.forcedOKLive nd lv hj]
    · simp [polar,eq]
  simp only [passes,ag,po,Bool.not_true,Bool.false_or,Bool.or_false] at pass
  simp only [lookup,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at pass
  exact ref _ pass.1.1.1 pass.1.1.2 pass.1.2 _ hj ((Mono.same_spec pass.2) ▸ lv)
def forceWords {B : Type} : List Nat → (List Nat → B) → B
  | [], f => f []
  | w::ws, f => lcForce w (fun u => forceWords ws (fun us => f (u::us)))
theorem forceWords_eq {B : Type} (ws : List Nat) (f : List Nat → B) :
    forceWords ws f = f ws := by
  induction ws generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [forceWords,lcForceEq,ih]
end SignedMemo

namespace WalkGuard
open SignedMemo
variable (good : Nat → Nat → List Nat → Bool)
abbrev Admissible := ∀ {fuel k t : Nat} {ws : List Nat}, ws.Nodup →
  LiveWord (lcMask 156) (lcGoal 156) k t ws.toFinset → k ≤ fuel → good fuel t ws = true
def permit (bank : Nat → State) (place : Nat → Nat) (N ceiling : Nat)
    (_ctx : List (List Nat)) (fuel t : Nat) (ws : List Nat) :=
  (decide (ceiling ≤ fuel) || !lookup bank place N fuel t ws) && CutFast.forcedOK fuel t ws && good fuel t ws
def search (bank : Nat → State) (place : Nat → Nat) (N ceiling fuel t : Nat) (ws : List Nat) :=
  CutFast.lcUFast 156 (permit good bank place N ceiling) fuel t [] ws
def one (bank : Nat → State) (place : Nat → Nat) (N i : Nat) :=
  let st := bank i
  forceWords st.2.2 fun ws => decide ws.Nodup && !search good bank place N st.1 st.1 st.2.1 ws
def passes (bank : Nat → State) (place : Nat → Nat) (N k t : Nat) (ws : List Nat) :=
  !search good bank place N (k+1) k t ws
theorem searchLive (valid : Admissible good) {bank place N ceiling fuel k t ws} (nd : ws.Nodup)
    (live : LiveWord (lcMask 156) (lcGoal 156) k t ws.toFinset) (cap : k ≤ fuel)
    (previous : ∀ i<N, (bank i).1 < ceiling →
      ∀ j ≤ (bank i).1, ¬LiveWord (lcMask 156) (lcGoal 156) j (bank i).2.1 (bank i).2.2.toFinset) :
    search good bank place N ceiling fuel t ws = true := by
  apply CutFast.lcUSearchToUFast
  apply CutFast.lcUSearchSound _ [] nd live cap
  intro ctx f j z xs xn xl le
  simp only [permit, valid xn xl le, CutFast.forcedOKLive xn xl le, Bool.and_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true']
  by_cases high : ceiling ≤ f
  · exact Or.inl high
  right
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [lookup,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have eqs := Mono.same_spec h.2
  exact previous _ h.1.1.1 (by rw [h.1.1.2]; omega) j (by rw [h.1.1.2]; exact le)
    (by rw [h.1.2,←eqs]; exact xl)
theorem sound (valid : Admissible good) {bank place N} (all : ∀ i<N, one good bank place N i=true) :
    ∀ k i, i<N → (bank i).1=k → ∀ j≤k, ¬LiveWord (lcMask 156) (lcGoal 156) j (bank i).2.1 (bank i).2.2.toFinset := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi eq j le live
    have hit := all i hi
    simp only [one,forceWords_eq,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hit
    have yes := searchLive good valid (bank:=bank) (place:=place) (N:=N) (ceiling:=k) hit.1 live le
      (fun p hp lt => ih _ lt _ hp rfl)
    rw [eq,yes] at hit
    exact Bool.noConfusion hit.2
theorem floor (valid : Admissible good) {fuel ut : Nat} {pins : List Nat}
    (masked : ∀ w∈pins, Masked (lcMask 156) w) (nd : pins.Nodup)
    (bank : Nat → SignedMemo.State) (slot : Nat→Nat) (N : Nat)
    (nodes : ∀ i<N, one good bank slot N i = true)
    (closed : ∀ t≤ut, ∀ i<2^pins.length, passes good bank slot N fuel t (rootWords pins i)=true) :
    Grade.Floor (lcMask 156) pins (lcGoal 156) (fuel+1) ut := by
  intro k t ht h
  by_contra! small
  have all : ∀ w ∈ insert 0 (insert (lcMask 156) pins.toFinset), Masked (lcMask 156) w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hs
    · simp [Masked]
    rcases Finset.mem_insert.mp hs with rfl|hp
    · simp [Masked]
    · exact masked w (List.mem_toFinset.mp hp)
  have pr : properWord (lcMask 156) (lcGoal 156) := by unfold properWord; decide +kernel
  obtain ⟨j,hj,u,hu,S,sub,live⟩ := Grade.compress pr all h
  have ss : S ⊆ pins.toFinset := by
    intro w hw
    rcases Finset.mem_insert.mp (sub hw) with z|next
    · exact ((liveWordProper live w hw).1 z).elim
    rcases Finset.mem_insert.mp next with z|included
    · exact ((liveWordProper live w hw).2 z).elim
    exact included
  obtain ⟨i,li,eq⟩ := rootToken pins S
  rw [Finset.inter_eq_right.mpr ss] at eq
  have yes := searchLive good valid (bank:=bank) (place:=slot) (N:=N) (ceiling:=fuel+1)
    ((rootWordSublist pins i).nodup nd) (eq.symm ▸ live) (by omega : j≤fuel)
    (fun p hp _ => sound good valid nodes _ _ hp rfl)
  have hit := closed u (by omega) i li
  simp [passes,yes] at hit
end WalkGuard

namespace EmptyGuard
def good (_ _ : Nat) (_ : List Nat) := true
theorem admissible : WalkGuard.Admissible good := by intro _ _ _ _ _ _ _; rfl
end EmptyGuard

namespace FreeWire
def cPass (filter : Nat → List Nat → Bool) (m g k : Nat) (fetch : Nat → List Nat → Cache) (ws : List Nat) :=
  decide (k+1 < ws.length) || !dagPartition false ws g (m ^^^ g) || !filter k ws ||
    (let e := fetch k ws; e.1 == k && Mono.same ws e.2)
def cOne (filter : Nat → List Nat → Bool) (m g : Nat) (fetch : Nat → List Nat → Cache) (e : Cache) :=
  let ws := e.2
  decide ws.Nodup && !ws.contains g && !freeMoves m ws (fun xs => !cPass filter m g (e.1-1) fetch xs)
theorem cSound {m g} {filter : Nat → List Nat → Bool} {bank : Nat → Cache} {place : Nat → List Nat → Nat} {N}
    (safe : ∀ {j k : Nat} {ws : List Nat}, ws.Nodup → j≤k → live m g j ws.toFinset → filter k ws=true)
    (gm : Masked m g) (bounded : ∀ k ws, place k ws < N)
    (checked : ∀ i<N,cOne filter m g (fun k ws => bank (place k ws)) (bank i) = true) :
    ∀ k i, i<N → (bank i).1=k → ∀ j≤k, ¬live m g j (bank i).2.toFinset := by
  intro k
  induction k with
  | zero =>
    intro i hi _ j hj l
    have e : j=0 := by omega
    subst j
    have hit := checked i hi
    simp only [cOne,Bool.and_eq_true,Bool.not_eq_true'] at hit
    exact (show g∉(bank i).2 by simpa using hit.1.2) (List.mem_toFinset.mp (l.1 ▸ Finset.mem_singleton_self _))
  | succ k ih =>
    intro i hi eq j hj l
    have hit := checked i hi
    simp only [cOne,Bool.and_eq_true,Bool.not_eq_true'] at hit
    cases j with
    | zero =>
      exact (show g∉(bank i).2 by simpa using hit.1.2) (List.mem_toFinset.mp (l.1 ▸ Finset.mem_singleton_self _))
    | succ j =>
      have nd : (bank i).2.Nodup := of_decide_eq_true hit.1.1
      let go := fun xs => !cPass filter m g ((bank i).1-1) (fun k ws => bank (place k ws)) xs
      have found := liftMove nd l (go:=go) (by
        intro xs xn lv
        dsimp only [go]
        rw [Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro ok
        have sz := (liveWidth j lv).1
        rw [List.toFinset_card_of_nodup xn] at sz
        have nc : ¬k+1<xs.length := by omega
        simp only [cPass,eq,Nat.add_one_sub_one,safe xn (show j≤k by omega) lv,Bool.not_true,Bool.false_or,nc,decide_false,Bool.false_or,separated gm lv,Bool.not_true,
          Bool.false_or,Bool.and_eq_true,beq_iff_eq] at ok
        exact ih _ (bounded _ _) ok.1 j (by omega) (Mono.same_spec ok.2 ▸ lv))
      exact Bool.noConfusion (found.symm.trans hit.2)
theorem cRoots {m g k N} {filter : Nat → List Nat → Bool} {bank : Nat → Cache} {place : Nat → List Nat → Nat} {roots : List Nat}
    (safe : ∀ {j k : Nat} {ws : List Nat}, ws.Nodup → j≤k → live m g j ws.toFinset → filter k ws=true)
    (gm : Masked m g) (nd : roots.Nodup) (bounded : ∀ k ws, place k ws < N)
    (checked : ∀ i<N, cOne filter m g (fun k ws => bank (place k ws)) (bank i) = true)
    (rt : ∀ i<2^roots.length, cPass filter m g k (fun k ws => bank (place k ws)) (rootWords roots i)=true) :
    ∀ {j s}, j≤k → s ⊆ roots.toFinset → ¬live m g j s := by
  intro j s hj sub l
  obtain ⟨i,hi,eq⟩ := rootToken roots s
  rw [Finset.inter_eq_right.mpr sub] at eq
  let ws := rootWords roots i
  have live' : live m g j ws.toFinset := eq ▸ l
  have s := (liveWidth j live').1
  rw [List.toFinset_card_of_nodup ((rootWordSublist roots i).nodup nd)] at s
  have nc : ¬ k+1<ws.length := by dsimp [ws]; omega
  have h : cPass filter m g k (fun k ws => bank (place k ws)) ws=true := rt i hi
  have fn : filter k ws=true := safe (show ws.Nodup from (rootWordSublist roots i).nodup nd) hj live'
  simp only [cPass,fn,Bool.not_true,Bool.false_or,nc,decide_false,Bool.false_or,separated gm live',Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at h
  exact cSound safe gm bounded checked _ _ (bounded _ _) h.1 j hj (Mono.same_spec h.2 ▸ live')
theorem splitBlock {p : Nat → Bool} (a n : Nat) (l : treeBlock a (n/2) p=true) (r : treeBlock (a+n/2) (n-n/2) p=true) : treeBlock a n p=true := by
  have e := @treeBlock_merge a (n/2) (n-n/2) p l r
  rwa [Nat.add_sub_of_le (Nat.div_le_self ..)] at e
end FreeWire

namespace WalkGuard
open SignedMemo
variable (good : Nat → Nat → List Nat → Bool)
def arc (fn : List Nat → Bool) (n t spare : Nat) (ws : List Nat) (a b : Nat) : Bool :=
  decide (a < b) &&
    (let rs := (ws.erase a).erase b
     lcForce (lcCov n t rs) fun base =>
       lcFastBin n t spare ws rs base a b (a &&& b) fn ||
       lcFastBin n t spare ws rs base a b (a ||| b) fn)
def stepRow (bank : Nat → State) (place : Nat → Nat) (N fuel t : Nat) (ws : List Nat) (a : Nat) :=
  let κ := permit good bank place N (fuel+1)
  let go := fun u => CutFast.lcUFast 156 κ fuel u [ws]
  let spare := fuel+2-(ws.length+t)
  (decide (0<t) && lcFastUn 156 t spare ws a (go (t-1))) ||
    ws.any (arc (go t) 156 t spare ws a)
def gated (bank : Nat → State) (place : Nat → Nat) (N fuel t : Nat) (ws : List Nat) :=
  decide (ws.length+t ≤ fuel+2) && decide (t ≤ fuel+1) && (lcCov 156 t ws == lcGoal 156) &&
    (decide (t=0 ∨ ws.length+t ≠ fuel+2) || lcUnate 156 ws) &&
    permit good bank place N (fuel+1) [] (fuel+1) t ws
def row (bank : Nat → State) (place : Nat → Nat) (N i a : Nat) :=
  let st := bank i
  forceWords st.2.2 fun ws =>
  decide ws.Nodup && decide (ws.length≤12) && !ws.contains (lcGoal 156) &&
    match st.1, ws[a]? with
    | fuel+1,some w => !gated good bank place N fuel st.2.1 ws || !stepRow good bank place N fuel st.2.1 ws w
    | _,_ => true
theorem rows {bank place N i} (all : ∀ a<12, row good bank place N i a=true) : one good bank place N i=true := by
  let ws := (bank i).2.2
  have first := all 0 (by decide)
  simp only [row,forceWords_eq,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at first
  obtain ⟨⟨⟨nd,length⟩,absent⟩,_⟩ := first
  simp only [one,forceWords_eq,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  refine ⟨nd,?_⟩
  cases eq : (bank i).1 with
  | zero => simpa only [search,CutFast.lcUFast] using absent
  | succ fuel =>
    apply Bool.eq_false_iff.mpr
    intro yes
    have y := yes
    simp only [search,CutFast.lcUFast,absent,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true] at y
    have go : gated good bank place N fuel (bank i).2.1 ws=true := by
      simpa only [gated,ws,Bool.and_eq_true,Bool.or_eq_true] using y.1
    have use (a : Nat) (am : a∈ws) (step : stepRow good bank place N fuel (bank i).2.1 ws a=true) : False := by
      obtain ⟨b,be⟩ := List.mem_iff_getElem?.mp am
      have bl := (List.getElem?_eq_some_iff.mp be).1
      have p := all b (by change b<(bank i).2.2.length at bl; omega)
      change (bank i).2.2[b]? = some a at be
      simp only [row,forceWords_eq,eq,be] at p
      change gated good bank place N fuel (bank i).2.1 (bank i).2.2=true at go
      change stepRow good bank place N fuel (bank i).2.1 (bank i).2.2 a=true at step
      simp [go,step] at p
    rcases y.2 with ⟨ht,ex⟩|ex
    · obtain ⟨a,am,ok⟩ := List.any_eq_true.mp ex
      exact use a am (Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr ⟨ht,ok⟩)))
    · obtain ⟨a,am,ok⟩ := List.any_eq_true.mp ex
      exact use a am (Bool.or_eq_true_iff.mpr (Or.inr ok))
theorem blockOfAll {a n : Nat} {f : Nat→Bool} (h : ∀ i : Nat, a ≤ i → i < a + n → f i = true) :
    treeBlock a n f = true := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    change (f a && treeBlock (a+1) k f)=true
    exact Bool.and_eq_true_iff.mpr ⟨h a le_rfl (by omega),ih (fun x lo hi => h x (by omega) (by omega))⟩
theorem rowChunk {bank place N a n}
    (h : treeBlock 0 (n*12) (fun j => row good bank place N (a+j/12) (j % 12)) = true) :
    treeBlock a n (one good bank place N)=true := by
  apply blockOfAll
  intro i il ir
  apply rows
  intro b hb
  have s := treeBlock_at h (i:=(i-a)*12+b) (Nat.zero_le _) (by omega)
  simpa only [show a+((i-a)*12+b)/12=i by omega,show ((i-a)*12+b) % 12=b by omega] using s
end WalkGuard

namespace RawLookup
structure Data where
  size : Nat
  buckets : Nat
  tagMod : Nat
  tag : Array Nat
  salt : Array Nat
  rows : Array (Array Nat)
  radix : Nat
  pinBase : Nat
  dictionary : Array Nat
  pins : List Nat
def digits : Array Nat := #[0,1,4096,4097,16777216,16777217,16781312,16781313,68719476736,68719476737,68719480832,68719480833,68736253952,68736253953,68736258048,68736258049]
def word (c : Nat) :=
  let d := fun i : Nat => digits[i % 16]?.getD 0
  let lo := (d c ||| ((d (c>>>4))<<<48) ||| ((d (c>>>8))<<<96) ||| (((c>>>12) % 2)<<<144))*4095
  lo ||| (((c>>>13)*((2^156-1)/4095))<<<156)
def finger (a : Array Nat) (i : Nat) := ((a[i/10]?.getD 0) >>> (6*(i % 10))) % 64
def slot (d : Data) (x : Nat) :=
  let i := (x/d.buckets + d.salt[x%d.buckets]?.getD 0)%d.size
  if finger d.tag i == x%d.tagMod then i else d.size
def extra (d : Data) : Nat → Nat → List Nat
  | 0,_ => []
  | j+1,x => if x=0 then [] else word (d.dictionary[x%d.radix]?.getD 0) :: extra d j (x/d.radix)
def state (d : Data) (i : Nat) : SignedMemo.State :=
  let v := ((d.rows[i/32]?.getD #[])[i % 32]?).getD 0
  (v % 16, (v/16) % 4, extra d 12 (v/(64*d.pinBase)) ++ rootWords d.pins ((v/64)%d.pinBase))
def check (good : Nat → Nat → List Nat → Bool) (d : Data) :=
  WalkGuard.one good (state d) (slot d) d.size
def root (good : Nat → Nat → List Nat → Bool) (d : Data) (fuel : Nat) (pins : List Nat) (t i : Nat) :=
  WalkGuard.passes good (state d) (slot d) d.size fuel t (rootWords pins i)
theorem lower {good d fuel ut pins} (valid : WalkGuard.Admissible good)
    (masked : ∀ w∈pins, Masked (lcMask 156) w) (nd : pins.Nodup)
    (all : treeBlock 0 d.size (check good d) = true)
    (roots : ∀ t≤ut, treeBlock 0 (2^pins.length) (root good d fuel pins t) = true) :
    Grade.Floor (lcMask 156) pins (lcGoal 156) (fuel+1) ut :=
  WalkGuard.floor good valid masked nd (state d) (slot d) d.size
    (fun _ hi => treeBlock_at all (Nat.zero_le _) (by simpa using hi))
    (fun t ht _ hi => treeBlock_at (roots t ht) (Nat.zero_le _) (by simpa using hi))
end RawLookup

namespace Group292
def pins : List Nat := ([3171843,12687372,17170480,524736,16910917,4228242,1061160] : List Nat).map RawLookup.word
def data : RawLookup.Data := ⟨67,11,32,#[0x3dc50100c00a000,0x48c007240000200,25924731604,0x6484c0248000,79233560117266,79966059061116928,137780790085],#[9,1,1,5,3,2,0,2,0,1,5],#[#[0,0,8024,0,48983,0,7640,114135,40151,57239,0,15767,0,0,0,32471,105687,0,112087,8136,142807,89495,0,96071,8152,64919,0,80599,0,0,0,0],#[163719,80583,0,138455,146903,153047,0,0,8088,0,150999,80343,0,0,171847,118679,0,0,0,0,73047,118663,0,113111,96087,118231,155095,130391,179911,145879,0,23895],#[7896,0,95703]],32,128,#[0,1056768,4227072,15859215,16908288,20342323,29857852,20082247,29596237,17173109,7399059,12688542,21398706,21139159,3176235,13744428,18231608,17972077,5289402,3696579,13212108,17695216],pins⟩
def places (i : Fin 312) : Fin 312 := Fin.ofNat _ (if i.val<156 then
    ([0,1,10,13,16,18,20,21,23] : List Nat).getD ((i.val/12) % 9) 0
  else ([3,4,11,14,15,19,24] : List Nat).getD ((i.val % 12) % 7) 0)
def nodes := RawLookup.check EmptyGuard.good data
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b0 : treeBlock 0 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b42 : treeBlock 42 25 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
theorem verified : treeBlock 0 67 nodes=true := (@treeBlock_merge 0 42 25 nodes b0 b42)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rawFloor : Grade.Floor 29223963 [27,27648,884736,28311552,1082369,2164738,8658952] 11871235 9 1 := by
  have f := RawLookup.lower (d:=data) (fuel:=8) (ut:=1) (pins:=pins) EmptyGuard.admissible (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
  exact Grade.floorRelabel places f (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Group292

namespace Minor29223963w381p6
theorem rawFloor : Grade.Floor 29223963 [27,27648,884736,28311552,1082369,2164738,8658952] 11871235 9 1 := Group292.rawFloor
end Minor29223963w381p6

namespace Group248
def pins : List Nat := ([7398433,25626690,8459429,1059146,19022352] : List Nat).map RawLookup.word
def data : RawLookup.Data := ⟨37,11,1,#[0,0,0,0],#[0,2,2,10,0,0,0,0,1,0,0],#[#[273813,12118,0,23510,0,30166,28630,21974,8150,0,0,0,20310,14230,0,4054,22230,29654,0,10198,30678,32709,12246,22486,0,0,28374,6102,2007,25558,27606,12182],#[0,0,16086,241237,17878]],16,32,#[0,1057,2113536,2114,16908288,33025123,15856805,25631975,7400811,26683722,9518575,24307249,27740754,27481781,20081498,529308],pins⟩
def places (i : Fin 312) : Fin 312 := Fin.ofNat _ (if i.val<156 then
    ([10,16,20,21,22] : List Nat).getD ((i.val/12) % 5) 0
  else ([11,12,14,15,17,19,24] : List Nat).getD ((i.val % 12) % 7) 0)
def nodes := RawLookup.check EmptyGuard.good data
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b0 : treeBlock 0 37 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
theorem verified : treeBlock 0 37 nodes=true := b0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rawFloor : Grade.Floor 24894464 [23552,753664,1082368,2164736,4329472] 7406592 8 1 := by
  have f := RawLookup.lower (d:=data) (fuel:=7) (ut:=1) (pins:=pins) EmptyGuard.admissible (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
  exact Grade.floorRelabel places f (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Group248

namespace Minor24894464w236p4
theorem rawFloor : Grade.Floor 24894464 [23552,753664,1082368,2164736,4329472] 7406592 8 1 := Group248.rawFloor
end Minor24894464w236p4

namespace N495
def spread4 (q : Nat) := ((q&&&1) ||| ((q&&&2)<<<11) ||| ((q&&&4)<<<22) ||| ((q&&&8)<<<33))
def expand (w : Nat) :=
  let v := spread4 w ||| (spread4 (w>>>4)<<<48) ||| (spread4 (w>>>8)<<<96) ||| (((w>>>12)&&&1)<<<144)
  (v*4095) ||| ((((w>>>13)*((2^156-1)/4095)))<<<156)
def u0 : FreeWire.Cut := (((0x3f8000000000 <<< 60 ||| 0x1001001000) <<< 60 ||| 0x1000001000000),[((0x38000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000000),((0x1c0000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000000000000),((0x40000000000 <<< 60 ||| 0x1000) <<< 60 ||| 0x1000000),((0x8000000000 <<< 60 ||| 0x1000000) <<< 60 ||| 0x1000000000000),((0x90000000000 <<< 60 ||| 0x1000000000) <<< 60 ||| 0x0)],4)
def u1 : FreeWire.Cut := (((0x3c7000000000 <<< 60 ||| 0x1001000001001) <<< 60 ||| 0x1),[((0x7000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1),((0x1c0000000000 <<< 60 ||| 0x1) <<< 60 ||| 0x0),((0x40000000000 <<< 60 ||| 0x1000) <<< 60 ||| 0x1),((0x81000000000 <<< 60 ||| 0x1000000000) <<< 60 ||| 0x0),((0x2000000000 <<< 60 ||| 0x1000000000001) <<< 60 ||| 0x0)],4)
def u2 : FreeWire.Cut := (((0x23f000000000 <<< 60 ||| 0x1001001000000) <<< 60 ||| 0x1000001000),[((0x7000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000),((0x38000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000000000),((0x8000000000 <<< 60 ||| 0x1000000) <<< 60 ||| 0x1000),((0x11000000000 <<< 60 ||| 0x1000000000) <<< 60 ||| 0x0),((0x2000000000 <<< 60 ||| 0x1000000000000) <<< 60 ||| 0x1000000000)],4)
def free : List FreeWire.Cut := [u0,u1,u2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem freeReady : ∀ f∈free, FreeWire.Scope (lcMask 156) (lcGoal 156) f := by
  apply FreeWire.allScopeOfTest
  decide +kernel
def f0 : CheapGrade.Bound := ⟨expand 23977727, [0x100cc03,0x5100c,0x280030,0x4002c0,0x81445,0x10892,0x1004228].map expand, 9, [0x401,0x802,0x1004000,0x1004,0x10000,8,0x105dc0f,0x80000,16,32,0x128cc33,0x2d103c,64,0x108dc47,0xd144d,0x281475,128,0x101cc93,0x5189e,0x2908b2,0x91cd7,512,0x100ce2b,0x105522c,0x1284238,0x108566d,0x1014aba,0x140cec3,0x4512cc,0x4816c5,0x410ad2,0x14042e8,0x6802f0].map expand⟩
def back0 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([0,12,96,157,158,96,96,96,96,96,24,159,96,36,161,162,48,96,60,164,72,84,96,108,165] : List Nat).getD i.val 96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f0Good : Grade.Floor f0.mask f0.pins ((lcGoal 156) &&& f0.mask) f0.lower 1 := by
  exact Grade.floorRelabel back0 Minor29223963w381p6.rawFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
def f1 : CheapGrade.Bound := ⟨expand 8327636, [0x71004,0x380010,0x81044,0x10090,0x120100].map expand, 8, [0x1004,0x10000,0x20000,0x80000,16,0x100000,0x3f1014,0xf1044,0x381054,0x71094,0x390090,0x910d4,0x171104,0x3a0110,0x1a1144,0x130190].map expand⟩
def back1 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([0,0,0,0,0,0,0,0,0,0,24,159,160,0,161,162,48,163,0,164,72,84,96,0,165] : List Nat).getD i.val 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f1Good : Grade.Floor f1.mask f1.pins ((lcGoal 156) &&& f1.mask) f1.lower 1 := by
  exact Grade.floorRelabel back1 Minor24894464w236p4.rawFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
def f2 : CheapGrade.Bound := ⟨expand 33089377, [0x180e401,0x380020,0x80441,0x1004220,0x902100].map expand, 8, [0x401,0x802000,0x1004000,0x80000,0x100000,32,0x1b8e421,0x188e441,0x380461,0x190e501,0xb82120,0x982541,0x180e621,0x1384220,0x1084661,0x1906320].map expand⟩
def back2 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([12,12,12,12,12,12,12,12,12,12,0,157,156,12,158,162,60,163,12,164,72,108,96,12,165] : List Nat).getD i.val 12)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f2Good : Grade.Floor f2.mask f2.pins ((lcGoal 156) &&& f2.mask) f2.lower 1 := by
  exact Grade.floorRelabel back2 Minor24894464w236p4.rawFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
def f3 : CheapGrade.Bound := ⟨expand 29879178, [0x180e802,0x70008,0x10882,0x1004208,0x822100].map expand, 8, [0x802,0x802000,0x1004000,0x10000,0x20000,8,0x187e80a,0x181e882,0x7088a,0x182e902,0x872108,0x832982,0x180ea0a,0x1074208,0x1014a8a,0x1826308].map expand⟩
def back3 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([0,0,0,0,0,0,0,0,0,0,12,157,156,0,158,159,36,160,0,161,84,108,96,0,165] : List Nat).getD i.val 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f3Good : Grade.Floor f3.mask f3.pins ((lcGoal 156) &&& f3.mask) f3.lower 1 := by
  exact Grade.floorRelabel back3 Minor24894464w236p4.rawFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
def facts : List CheapGrade.Bound := [f0,f1,f2,f3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ready : CheapGrade.Ready (lcMask 156) (lcGoal 156) 1 facts := by
  intro f hf
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact ⟨f0Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f1Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f2Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f3Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
def good (k t : Nat) (ws : List Nat) := FreeWire.allow free k t ws && CheapGrade.allow 1 facts k t ws
theorem admissible : WalkGuard.Admissible good := fun nd v le => Bool.and_eq_true_iff.mpr
  ⟨FreeWire.allowLive freeReady nd v le,CheapGrade.allowed ready nd v le⟩
end N495

namespace Group495
def pins : List Nat := ([25226243,462860,3670064,529477,67730,9576704,16794152] : List Nat).map RawLookup.word
def data : RawLookup.Data := ⟨181,47,64,#[0xf80ba97c8599d02,0xc001800e5c0813,0xcb9ee96ce3c0000,0x40c80f60000000,0x9bf32864809e4,0xf1ec00ff800126a,0xcd2e1fa65e00020,0x5cdd28f727f3875,6275309534220299,0x752549a8d300480,0x57faa70127483bf,7045199142519737,0xe80000e80640e40,0x967040000380feb,0xb21485039030002,64216690535151,9390551968209263,0xdc6de9b0300f940,32],#[0,0,4,2,7,0,0,30,7,0,6,1,6,0,15,0,11,9,6,0,25,3,16,8,9,0,37,3,19,4,4,4,9,1,12,1,6,0,0,5,0,5,4,0,1,3,0],#[#[677966247,12082024,147433,155625,309225,425432,315368,262121,0,16493928,22328296,13251560,0,366487,1080617383,0,11081576,0,0,407512,0,0,0,431831,19590120,90025,169960,73705,137193,1181305255,0,0],#[0,466904,258025,384472,0,1360249575,0,6879656,17926888,333800,0,12670888,376792,325608,21804520,311273,20690792,0,409560,380888,1224452455,0,90089,401240,0,466392,178152,341992,139241,0,0,106217],#[187880,456664,31006552,372696,163305,18074344,20056040,17554664,285673,202728,21653480,81385,465880,425944,423896,25411416,253929,245737,1154581223,350184,16838568,22210536,474840,194537,211944,0,0,31522712,0,491352,219112,10001640],#[19410856,32745,408536,227304,18436008,356312,233449,13735656,384984,0,73577,19118952,19557864,7970024,49129,65449,97257,286697,161769,114153,8170,113641,261609,0,0,196585,0,14349800,0,12220904,0,0],#[0,392920,416599,14316520,0,6904232,0,0,0,21223144,163817,7412584,282601,0,358360,0,16321896,0,812208551,1158400231,415575,245609,1051264359,65513,145385,106473,24895192,114665,307177,29990616,0,0],#[153577,57321,364439,30498712,253673,195561,10549160,360408,433367,0,0,448472,499608,0,483224,11687400,375768,1047595367,1148815591,440280,1325114727]],64,128,#[0,25190400,196608,25689103,1572864,28896307,4132924,25754695,988237,3675253,25291923,465054,3737778,597207,990431,3742967,26406147,9908492,12198192,10106181,26934599,10433869,12203381,9644434,26471827,9910686,12265906,10173911,25226795,17257004,20464184,17323629,25755247,20469373,16861882,25292475,17259198,26370856,26406699,26702636,28992312,26900333,26438586,7183575,32373975,16692549,16230802,13090247,16297427,23909997,24106605,23448250,25021114,21356239,23645939,7148284,32957224,29816653,8262508,32566194,7799736],pins⟩
def places (i : Fin 312) : Fin 312 := Fin.ofNat _ (if i.val<156 then
    ([0,1,10,13,16,18,20,21,22,23] : List Nat).getD ((i.val/12) % 10) 0
  else ([2,3,4,11,12,14,15,17,19,24] : List Nat).getD ((i.val % 12) % 10) 0)
def nodes := RawLookup.check N495.good data
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b0 : treeBlock 0 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b42 : treeBlock 42 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b84 : treeBlock 84 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b126 : treeBlock 126 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b168 : treeBlock 168 13 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
theorem verified : treeBlock 0 181 nodes=true := (@treeBlock_merge 0 168 13 nodes (@treeBlock_merge 0 84 84 nodes (@treeBlock_merge 0 42 42 nodes b0 b42) (@treeBlock_merge 84 42 42 nodes b84 b126)) b168)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rawFloor : Grade.Floor 33553439 [31,31744,1015808,1082369,2164738,4329476,8658952] 16065539 11 2 := by
  have f := RawLookup.lower (d:=data) (fuel:=10) (ut:=2) (pins:=pins) N495.admissible (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
  exact Grade.floorRelabel places f (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem closes495 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 2 (rootWords full123883Raw 495).toFinset) : False := by
  have low := Grade.atRoot rawFloor live (by decide +kernel) (by unfold maskedFlat; decide +kernel) (by decide +kernel)
  have flat : (flatSet 33553439 (rootWords full123883Raw 495).toFinset).card = 1 := by decide +kernel
  omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem closes495one {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 495).toFinset) : False := by
  have one : Grade.Floor 33553439 [31,31744,1015808,1082369,2164738,4329476,8658952] 16065539 11 1 := by
    intro n t ht; exact rawFloor n t (by omega)
  have low := Grade.atRoot one live (by decide +kernel) (by unfold maskedFlat; decide +kernel) (by decide +kernel)
  have flat : (flatSet 33553439 (rootWords full123883Raw 495).toFinset).card = 1 := by decide +kernel
  omega
end Group495

namespace Minor33553439w493p4
theorem closes495 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 2 (rootWords full123883Raw 495).toFinset) : False := Group495.closes495 cap live
theorem closes495one {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 495).toFinset) : False := Group495.closes495one cap live
theorem rawFloor : Grade.Floor 33553439 [31,31744,1015808,1082369,2164738,4329476,8658952] 16065539 11 2 := Group495.rawFloor
end Minor33553439w493p4

namespace F766
open FreeWire
def cut17 : FreeWire.Cut := (((0x22000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000000001),[((0x2000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1),((0x2000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000000000)],2)
def cut3 : FreeWire.Cut := (((0x6b000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1001001001),[((0x8000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1001000),((0xb000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1001001),((0x20000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1001),((0x2a000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000001001)],5)
def cut28 : FreeWire.Cut := (((0x48000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1001000000),[((0x8000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000000),((0x8000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000000000)],2)
def cut27 : FreeWire.Cut := (((0x108000000000 <<< 60 ||| 0x1) <<< 60 ||| 0x1000000),[((0x8000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000000),((0x8000000000 <<< 60 ||| 0x1) <<< 60 ||| 0x0)],2)
def cut29 : FreeWire.Cut := (((0x6b000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1001001001),[((0x8000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1001000),((0xb000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1001001),((0x20000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1001),((0xa000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000000000)],4)
def cut18 : FreeWire.Cut := (((0x28000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000001000),[((0x8000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000),((0x8000000000 <<< 60 ||| 0x0) <<< 60 ||| 0x1000000000)],2)
def cuts : List FreeWire.Cut := [cut17,cut3,cut28,cut27,cut29,cut18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ready : ∀ f∈cuts, FreeWire.Scope (lcMask 156) (lcGoal 156) f := by
  apply FreeWire.allScopeOfTest
  decide +kernel
def good := FreeWire.allow cuts
theorem admissible : WalkGuard.Admissible good := fun nd v le => FreeWire.allowLive ready nd v le
end F766

namespace Group766
def pins : List Nat := ([199686,1839112,6291504,8389056,263763,19409028,13795328] : List Nat).map RawLookup.word
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def data : RawLookup.Data := ⟨349,83,32,#[0x19308160075a00e,0x74641a502014001,0x3400013c001500f,0x71c7d774e11e,0x28034068679c0c7,0x200308100713006,0x4d15933167c7555,0x6c71494907861c9,0x3407ce01a2c2090,0x4c57d84c36dd28b,0x9e6964ca14a40a,0x197180404011557,0x3950590c60854ce,0x39740d39350d542,0x548395202155741,0x30f35139b6cd256,0xda4cb08c51f006,0x54e056652715280,0xf7c80140146c4,0x5c32de3822576dd,0x40370f74510a60b,0x28c59b7870c465e,5990155980722197,0x44421b19f30c2c0,0x51c10944518260c,0x3cd5dd40035c103,0x4930163d955b143,0x54a08005048d308,0xc80007820114cf,0xdc48c000500013,0xa58b142719601,80251802542516034,0x5c03801111053d9,7903995182711120,0x805a71b185000],#[16,74,15,32,1,4,20,2,23,10,12,3,158,95,0,8,6,1,39,46,0,14,54,74,4,40,19,3,90,60,99,9,4,2,23,10,28,6,5,19,8,27,2,3,11,72,1,10,5,26,0,1,6,3,10,0,9,0,0,12,4,3,65,57,10,31,21,7,16,0,75,4,9,6,16,10,43,125,2,70,5,38,23],#[#[9994072,0,20576407,27487640,0,10518232,11163351,8518296,22214104,17461080,20600214,12172184,7977624,211672,781808215,23756248,14797655,17469144,471350039,14805719,10059352,0,368088,0,0,400856,22134168,0,0,163673,6323095,14871511],#[130777,105368,171737,6388375,392664,15395799,0,0,17428184,26852760,12156632,73561,8944215,196569,24492439,188120,28686743,14282392,12155608,0,14323352,9535063,0,504904343,1213754967,12777432,0,7879320,17490904,22035864,13302488,783446615],#[12220248,18100120,1522028951,14348184,212696,10647128,14315288,12180440,12161943,26589656,22134552,23722200,21165463,20114392,9558871,23763160,216984,22318552,1600948631,20577431,29735128,32729,7936728,17395416,5840472,14839639,1889138775,19032024,274393,25017752,851079767,106392],#[10091224,6913816,25541080,12122007,17419224,6389399,9451415,7978648,9566935,1701408983,28950168,945303062,23787992,20479383,12187352,777550423,26587608,225177,10075928,29751447,23706520,98009,15843096,14281432,12170136,16891544,57240,23817688,17491928,89817,1421358487,327064],#[10608344,10600088,14249624,22117464,343513,17411992,22244824,1528979927,194521,17936280,14847703,21720472,14184344,6913688,19000024,1600813463,23756120,375257,393112,10092248,73625,1421366679,1423535127,14346136,359831,114585,28178839,18015127,23755096,18986904,9533015,26603927],#[19001048,0,233432,315352,572013078,29489368,9042648,8928919,9556823,22149336,0,20641175,12106712,11566679,25802648,7880344,21689816,20680086,12113815,12178392,12171160,12630871,19063768,0,28061144,0,17313688,23706008,22215128,0,18903000,282520],#[12219352,23648663,122841,678459991,1421440087,1589144,20544663,14282456,29736152,307159,17415064,24755608,23689432,9564887,16281,1701327255,23723224,778662551,14274456,376281,12211159,23824855,645429847,18968280,23690456,578304663,5783192,12154584,1902803159,0,73689,1701335447],#[20569495,13236952,12228312,1902938327,23817624,0,0,13301464,23785944,11697752,163801,1600903447,14315416,12778456,40856,14225304,13155031,19031896,26588632,10091096,10647256,155608,20113368,8154,18050968,22150360,781865815,23624152,298969,10114903,12170200,1515731095],#[22191320,10639063,225241,1511537047,22124951,19064792,7371608,777533079,383383,14249688,10076056,23890392,12072856,204760,12220376,23764184,1314421782,23866840,23707032,18624216,779105175,23786968,14692247,23747031,12081048,18984856,777541271,22216152,19039960,7895768,0,0],#[114649,23755224,12188376,0,0,1515747415,0,0,12746584,24222103,779113367,22293976,16478104,1315993878,22125975,1600950679,17492952,12090328,12614487,14346200,351705,0,286616,129753,18993112,7356312,10092120,1316518038,195545,1600747671,1600919703,23608728],#[1421455767,14773847,25016728,153560,23816664,14266264,0,23607704,0,1522020759,5799512,14347160,0,21625048,28949912,23891416,384407,12219224,13138647,0,0,0,777566807,22244760,370687511,645478999,19548119,1515732119,147160]],64,128,#[0,2052,3078,262144,461830,786432,1841164,1842190,2038798,2359296,6491190,8130616,265815,462423,1840731,6555251,6753911,8132219,19671172,20723852,23603380,23865524,24918204,19672791,20725471,23867127,13797380,13863942,14057472,14581760,14585864,14654478,15892528,14059091,14126679,16156275,33204356,33466500,33468119,8391108,8392134,8588742,10228168,10230220,10427854,8652755,8654807,8851415,10229723,27797956,28061655,13795776,13864390,14059475,14127063,14680560,14944243],pins⟩
def places (i : Fin 312) : Fin 312 := Fin.ofNat _ (if i.val<156 then
    ([1,6,7,13,16,18,21,22,23] : List Nat).getD ((i.val/12) % 9) 0
  else ([2,3,4,8,9,11,12,14,17,19,24] : List Nat).getD ((i.val % 12) % 11) 0)
def nodes := RawLookup.check F766.good data
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b0 : treeBlock 0 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b42 : treeBlock 42 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b84 : treeBlock 84 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b126 : treeBlock 126 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b168 : treeBlock 168 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b210 : treeBlock 210 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b252 : treeBlock 252 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b294 : treeBlock 294 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b336 : treeBlock 336 13 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
theorem verified : treeBlock 0 349 nodes=true := (@treeBlock_merge 0 336 13 nodes (@treeBlock_merge 0 168 168 nodes (@treeBlock_merge 0 84 84 nodes (@treeBlock_merge 0 42 42 nodes b0 b42) (@treeBlock_merge 84 42 42 nodes b84 b126)) (@treeBlock_merge 168 84 84 nodes (@treeBlock_merge 168 42 42 nodes b168 b210) (@treeBlock_merge 252 42 42 nodes b252 b294))) b336)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rawFloor : Grade.Floor 32472030 [960,30720,983040,31457280,2164802,4329604,17318416] 15016130 11 1 := by
  have f := RawLookup.lower (d:=data) (fuel:=10) (ut:=1) (pins:=pins) F766.admissible (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
  exact Grade.floorRelabel places f (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem closes766 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 766).toFinset) : False := by
  have low := Grade.atRoot rawFloor live (by decide +kernel) (by unfold maskedFlat; decide +kernel) (by decide +kernel)
  have flat : (flatSet 32472030 (rootWords full123883Raw 766).toFinset).card = 1 := by decide +kernel
  omega
end Group766

namespace Minor32472030w734p6
theorem closes766 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 766).toFinset) : False := Group766.closes766 cap live
end Minor32472030w734p6

namespace LocalGrade
def spread4 (q : Nat) := ((q&&&1) ||| ((q&&&2)<<<11) ||| ((q&&&4)<<<22) ||| ((q&&&8)<<<33))
def expand (w : Nat) :=
  let v := spread4 w ||| (spread4 (w>>>4)<<<48) ||| (spread4 (w>>>8)<<<96) ||| (((w>>>12)&&&1)<<<144)
  (v*4095) ||| ((((w>>>13)*((2^156-1)/4095)))<<<156)
def back (fallback : Nat) (x : Fin 312) : Fin 312 := let a := ([0, 12, 156, 157, 999, 24, 36, 48, 158, 999, 60, 159, 160, 72, 999, 161, 84, 162, 96, 999, 999, 999, 999, 999, 999] : List Nat).getD x.val fallback
  Fin.ofNat _ (if a=999 then fallback else a)
def c0 : Grade.CF := (expand 30382588, [25362528, 786816, 264228, 8458376, 17432592, 4227392].map expand,9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem c0Good : Grade.Floor c0.1 c0.2.1 ((lcGoal 156) &&& c0.1) c0.2.2 1 := by
  exact Grade.floorRelabel (back 0) gc507360s492Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
def c1 : Grade.CF := (expand 12949996, [4233228, 8454240, 264228, 4227392].map expand,8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem c1Good : Grade.Floor c1.1 c1.2.1 ((lcGoal 156) &&& c1.1) c1.2.2 1 := by
  exact Grade.floorRelabel (back 0) gc372064s294Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
def c2 : Grade.CF := (expand 29321187, [3171843, 25362528, 262689, 8455298, 2113856].map expand,9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem c2Good : Grade.Floor c2.1 c2.2.1 ((lcGoal 156) &&& c2.1) c2.2.2 1 := by
  exact Grade.floorRelabel (back 24) gc506895s357Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
def c3 : Grade.CF := (expand 33289690, [3171330, 4231192, 524672, 18489360, 6340928].map expand,9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem c3Good : Grade.Floor c3.1 c3.2.1 ((lcGoal 156) &&& c3.1) c3.2.2 1 := by
  exact Grade.floorRelabel (back 0) gc473550s395Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
def c4 : Grade.CF := (expand 25095029, [3170817, 4229140, 16908384, 18489360, 6340928].map expand,9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem c4Good : Grade.Floor c4.1 c4.2.1 ((lcGoal 156) &&& c4.1) c4.2.2 1 := by
  exact Grade.floorRelabel (back 12) gc439725s391Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
def c5 : Grade.CF := (expand 10831843, [8454240, 262528, 262689, 2113856].map expand,8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem c5Good : Grade.Floor c5.1 c5.2.1 ((lcGoal 156) &&& c5.1) c5.2.2 1 := by
  exact Grade.floorRelabel (back 24) gc371723s300Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
def c6 : Grade.CF := (expand 29321187, [25362528, 786816, 262689, 8455298, 2113856].map expand,9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem c6Good : Grade.Floor c6.1 c6.2.1 ((lcGoal 156) &&& c6.1) c6.2.2 1 := by
  exact Grade.floorRelabel (back 24) gc506895s364Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
def c7 : Grade.CF := (expand 29321187, [3171843, 786816, 262689, 8455298, 2113856].map expand,9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem c7Good : Grade.Floor c7.1 c7.2.1 ((lcGoal 156) &&& c7.1) c7.2.2 1 := by
  exact Grade.floorRelabel (back 24) gc506895s361Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
def c8 : Grade.CF := (expand 12949996, [4233228, 8454240, 264228, 8458376].map expand,8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem c8Good : Grade.Floor c8.1 c8.2.1 ((lcGoal 156) &&& c8.1) c8.2.2 1 := by
  exact Grade.floorRelabel (back 0) gc372064s102Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
def c9 : Grade.CF := (expand 10831843, [2115075, 8454240, 262689, 8455298].map expand,8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem c9Good : Grade.Floor c9.1 c9.2.1 ((lcGoal 156) &&& c9.1) c9.2.2 1 := by
  exact Grade.floorRelabel (back 24) gc371723s101Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
def facts : List Grade.CF := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ready : Grade.Ready (lcMask 156) (lcGoal 156) 1 facts := by
  intro f hf
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨c0Good,by decide +kernel,by unfold maskedFlat; decide +kernel⟩
  · exact ⟨c1Good,by decide +kernel,by unfold maskedFlat; decide +kernel⟩
  · exact ⟨c2Good,by decide +kernel,by unfold maskedFlat; decide +kernel⟩
  · exact ⟨c3Good,by decide +kernel,by unfold maskedFlat; decide +kernel⟩
  · exact ⟨c4Good,by decide +kernel,by unfold maskedFlat; decide +kernel⟩
  · exact ⟨c5Good,by decide +kernel,by unfold maskedFlat; decide +kernel⟩
  · exact ⟨c6Good,by decide +kernel,by unfold maskedFlat; decide +kernel⟩
  · exact ⟨c7Good,by decide +kernel,by unfold maskedFlat; decide +kernel⟩
  · exact ⟨c8Good,by decide +kernel,by unfold maskedFlat; decide +kernel⟩
  · exact ⟨c9Good,by decide +kernel,by unfold maskedFlat; decide +kernel⟩
end LocalGrade

namespace LocalGuard
def good := Grade.allow 1 LocalGrade.facts []
theorem valid : WalkGuard.Admissible good := fun nd live cap => Grade.allowed LocalGrade.ready [] nd live cap
end LocalGuard

namespace Group507
def pins : List Nat := ([3171843,4233244,25362528,786816,264741,8459402,18489360,6340928] : List Nat).map RawLookup.word
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def data : RawLookup.Data := ⟨491,83,64,#[0x8c7700000900,0xe40881d80000031,0xc527e01f02df52,0x40e02c8eb007340,19696611328,275595714566,0x35b000018640aab,0x4530000004425cf,0x2750001f3f84280,0x540e4000fc21f40,35601385717,0x80020f80429300,0x602efb49e02feb5,0x1ad07958020f100,0xda103800a00e381,0x240c003c0005d5,0xc09de300fc08e4,8595568000,0xce0010080140000,3161105367040,1056964612,0xc006420006a3000,0x1693b1c47b01a40,0xfd4818ac0bf1b00,0x2c009140021400,0x3230003b1013000,0xdd88bb2b8f81000,0xebdbe5000900013,0xa09a278b1ac0f40,0x478a803bff2290,0x350006fe7cab7d,0x6f500000003ea80,0xfe5000cc0000000,0x300238c001a000,0xa5e2177ef03703e,0x46f6ca80d12a000,0x5b8003700001a,0xa80000fc0ef0031,0x4c0174a403c0000,0x4c07d038a8749e9,0xc3800e8cb5a45c6,0x9ca7341a9b34,0xb6202701a3c0,0x8814f9c32b0a605,0xebf000cf5f4028e,0xc40000019001,0xa1a02ae80b00000,0x33f2400046a18d7,0xe80b80000017,0],#[1,0,3,22,13,9,1,6,2,6,0,2,0,5,9,6,6,32,2,13,0,9,0,0,0,1,11,0,1,0,4,3,20,0,0,1,7,2,0,2,5,3,0,0,2,5,0,2,0,0,0,9,3,5,1,8,2,23,13,3,4,9,9,3,1,0,0,2,45,1,7,8,5,0,6,4,3,0,2,3,0,2,0],#[#[0,851160,0,65136215,0,113112,107179671,178008,0,0,130787735,0,0,0,0,654552,292503,551896,0,455127,96848791,872408,99083863,0,227224,0,620440,18367238486,341848,96587543,0,96946071],#[599767,0,875992,389976,63399703,0,670168,555480,0,1060312,107059415,0,48458519,325528,0,0,0,0,1013208,0,388952,78079255,879576,0,48462103,0,0,0,667096,145240,0,751064],#[883160,0,0,0,107501783,130050455,517848,225112,10540753046,61040407,0,0,0,0,341720,18335785046,0,65397463,809431,97193863,880600,472472,0,0,44952,96978839,0,13768279062,276184,130132311,849624,0],#[0,107435095,0,16739975318,111987415,111990999,65234583,0,48573015,653016,0,0,0,0,0,921560,107564247,306904,0,79963735,142677399,0,0,142922967,50719511,925144,12981880342,0,96663,107418775,777688,1011544],#[59109783,323288,0,957912,78145943,765848,0,874456,668632,130804055,143246807,326872,107439703,77984535,757720,0,82174551,0,113636183,0,1027032,92792519,63403287,96800407,0,0,761304,0,0,881624,142971287,143525335],#[116185303,1026520,0,96980631,0,1191384,97177479,391000,0,782296,0,665560,65397335,18304332054,0,1111512,0,0,0,0,0,0,0,48278295,0,128443607,843224,0,244184,128410967,0,0],#[228696,28568,0,0,82257047,0,0,0,765912,0,0,0,1075671,0,0,0,0,0,0,0,111636823,142979479,0,0,128265303,130507223,0,634328,0,308952,1125848,96978583],#[110424,77720,48509527,50721559,78079319,128683415,0,273880,325336,956376,0,126808,847832,142971351,1013592,1126360,0,421592,767896,0,0,31192,192279,0,650712,0,0,0,550872,0,128472,1042903],#[0,0,14871513238,143445207,0,0,554456,472536,437720,130755015,107580631,1120216,782168,107220183,373656,0,0,1119704,0,0,1193432,130247063,929752,12249,0,355800,0,227160,518104,96986775,1027544,15833],#[962008,142972311,106977495,683480,995224,943831,58831255,0,142923159,109809559,882648,143230295,30616,1191640,65054359,521688,323480,1157591,0,0,176088,0,0,302552,372632,0,0,0,0,0,388056,632792],#[0,0,0,0,0,842968,0,0,159559,73888087,0,0,1127896,0,0,391640,130361559,0,485336,130779543,16744417558,0,259544,0,60843799,375256,649176,142841047,488920,423640,0,0],#[1168855,77621655,142830999,71774615,79768,107435351,96685847,142993751,101420823,0,80079191,0,142873815,0,0,107337943,50705175,0,784216,0,994776,847576,0,257752,0,0,0,927704,0,0,0,143218071],#[0,107435223,960472,88565079,0,14297,1094871,617880,142775639,733128,175960,211287,60846423,60888,1029592,621976,225176,374680,96571159,357848,997272,685528,113652502,0,130539735,632664,142987607,339800,130507095,1193688,228760,636760],#[387928,327064,0,0,0,650456,343384,0,145461143,0,519896,1011160,0,0,485208,931288,82176215,825047,107564183,10519699990,130780055,487256,143254743,77982103,390104,373720,749016,142988631,99323671,488792,0,0],#[107175063,63386903,490840,0,241368,0,534231,0,0,974039,0,0,0,0,0,470936,0,339672,142995799,0,48313111,343256,424408,617944,46412439,474520,130780567,0,0,996824,58962327,107437143],#[757656,0,0,0,61203287,61206871,0,648920,0,0,0]],128,256,#[0,513,1026,1056768,2113536,2114049,2052,4104,16,6172,4227072,7398915,4233757,7405087,32,8454144,16908288,20080131,64,28534371,29595772,262144,3436071,4495933,7667263,25627237,128,8459915,11630219,12688542,15859359,25367786,29596926,8724143,11894447,12951231,25632495,20604435,22722588,26943600,18754101,26948762,31177886,26155196,27213503,256,7399235,6347100,7405407,6340960,23249216,31703392,32761699,6605669,6609789,31968101,14800330,31708650,24830288,33284464,3958659,5020060,789413,5020605,9246090,9248687,17695104,18751888,7127488,8185795,7130085,25092560,26149344],pins⟩
def places (i : Fin 312) : Fin 312 := Fin.ofNat _ (if i.val<156 then
    ([0,1,5,6,7,10,13,16,18] : List Nat).getD ((i.val/12) % 9) 0
  else ([2,3,8,11,12,15,17] : List Nat).getD ((i.val % 12) % 7) 0)
def nodes := RawLookup.check LocalGuard.good data
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b0 : treeBlock 0 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b42 : treeBlock 42 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b84 : treeBlock 84 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b126 : treeBlock 126 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b168 : treeBlock 168 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b210 : treeBlock 210 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b252 : treeBlock 252 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b294 : treeBlock 294 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b336 : treeBlock 336 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b378 : treeBlock 378 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b420 : treeBlock 420 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b462 : treeBlock 462 29 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
theorem verified : treeBlock 0 491 nodes=true := (@treeBlock_merge 0 336 155 nodes (@treeBlock_merge 0 168 168 nodes (@treeBlock_merge 0 84 84 nodes (@treeBlock_merge 0 42 42 nodes b0 b42) (@treeBlock_merge 84 42 42 nodes b84 b126)) (@treeBlock_merge 168 84 84 nodes (@treeBlock_merge 168 42 42 nodes b168 b210) (@treeBlock_merge 252 42 42 nodes b252 b294))) (@treeBlock_merge 336 84 71 nodes (@treeBlock_merge 336 42 42 nodes b336 b378) (@treeBlock_merge 420 42 29 nodes b420 b462)))
def seqS431 : List Nat := ([3171843,4233244,25362528,786816,264741,18489360,6340928] : List Nat).map RawLookup.word
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rawFloorS431 : Grade.Floor 507375 [15,480,15360,491520,33825,135300,270600] 337123 10 1 := by
  have f := RawLookup.lower (d:=data) (fuel:=9) (ut:=1) (pins:=seqS431) LocalGuard.valid (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
  exact Grade.floorRelabel places f (by decide +kernel) (by decide +kernel) (by decide +kernel)
def seqS367 : List Nat := ([3171843,4233244,25362528,786816,264741,8459402,6340928] : List Nat).map RawLookup.word
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rawFloorS367 : Grade.Floor 507375 [15,480,15360,491520,33825,67650,270600] 337123 10 1 := by
  have f := RawLookup.lower (d:=data) (fuel:=9) (ut:=1) (pins:=seqS367) LocalGuard.valid (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
  exact Grade.floorRelabel places f (by decide +kernel) (by decide +kernel) (by decide +kernel)
def seqS487 : List Nat := ([3171843,4233244,25362528,264741,8459402,18489360,6340928] : List Nat).map RawLookup.word
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rawFloorS487 : Grade.Floor 507375 [15,480,15360,33825,67650,135300,270600] 337123 10 1 := by
  have f := RawLookup.lower (d:=data) (fuel:=9) (ut:=1) (pins:=seqS487) LocalGuard.valid (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
  exact Grade.floorRelabel places f (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem closes959 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 959).toFinset) : False := by
  have low := Grade.atRoot rawFloorS431 live (by decide +kernel) (by unfold maskedFlat; decide +kernel) (by decide +kernel)
  have flat : (flatSet 507375 (rootWords full123883Raw 959).toFinset).card = 2 := by decide +kernel
  omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem closes895 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 895).toFinset) : False := by
  have low := Grade.atRoot rawFloorS367 live (by decide +kernel) (by unfold maskedFlat; decide +kernel) (by decide +kernel)
  have flat : (flatSet 507375 (rootWords full123883Raw 895).toFinset).card = 2 := by decide +kernel
  omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem closes1015 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 1015).toFinset) : False := by
  have low := Grade.atRoot rawFloorS487 live (by decide +kernel) (by unfold maskedFlat; decide +kernel) (by decide +kernel)
  have flat : (flatSet 507375 (rootWords full123883Raw 1015).toFinset).card = 2 := by decide +kernel
  omega
end Group507

namespace GP507375c9w431p5
theorem closes959 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 959).toFinset) : False := Group507.closes959 cap live
theorem closes895 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 895).toFinset) : False := Group507.closes895 cap live
theorem closes1015 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 1015).toFinset) : False := Group507.closes1015 cap live
end GP507375c9w431p5

namespace TopGrade
def spread4 (q : Nat) := ((q&&&1) ||| ((q&&&2)<<<11) ||| ((q&&&4)<<<22) ||| ((q&&&8)<<<33))
def expand (w : Nat) :=
  let v := spread4 w ||| (spread4 (w>>>4)<<<48) ||| (spread4 (w>>>8)<<<96) ||| (((w>>>12)&&&1)<<<144)
  (v*4095) ||| ((((w>>>13)*((2^156-1)/4095)))<<<156)
def back (fallback : Nat) (x : Fin 312) : Fin 312 := let a := ([0, 12, 156, 157, 999, 24, 36, 48, 158, 999, 60, 159, 160, 72, 999, 161, 84, 162, 96, 999, 108, 120, 132, 144, 999] : List Nat).getD x.val fallback
  Fin.ofNat _ (if a=999 then fallback else a)
def f0 : CheapGrade.Bound := ⟨expand 8190741, [3170305, 4227092, 786688, 262661, 1583120].map expand,9,[1, 1056768, 4, 16, 7397397, 262144, 524288, 3956993, 5013780, 3432965, 4489749, 787205, 3696657, 5810196, 1845520, 1845781].map expand⟩
def f1 : CheapGrade.Bound := ⟨expand 29327331, [3170307, 25362528, 786816, 262689, 18491392, 2117952].map expand,10,[1, 1056768, 2113536, 32, 16908288, 64, 28532835, 262144, 524288, 256, 3957123, 26149344, 3432995, 25625185, 787361, 20604931, 26945632, 18753920, 18754081, 3174723, 27480416, 2904512, 2380641, 20609344].map expand⟩
def f2 : CheapGrade.Bound := ⟨expand 29327331, [3170307, 25362528, 786816, 262689, 8455298, 2117952].map expand,10,[1, 2, 2113536, 32, 8454144, 64, 28532835, 262144, 128, 256, 3957123, 26149344, 3432995, 25625185, 787361, 11625603, 25363682, 9241986, 8717987, 3174723, 27480416, 2904512, 2380641, 10573250].map expand⟩
def f3 : CheapGrade.Bound := ⟨expand 20872033, [3170305, 16908384, 786688, 262689, 18491392, 2117952].map expand,8,[1, 1056768, 2113536, 32, 16908288, 64, 20078689, 262144, 524288, 256, 3956993, 17695072, 3432993, 17171041, 787233, 20604929, 18491488, 18753792, 18754081, 3174721, 19026272, 2904384, 2380641, 20609344].map expand⟩
def f4 : CheapGrade.Bound := ⟨expand 32767066, [3170306, 4227096, 25362496, 8455178, 17967120, 6344768].map expand,8,[2, 1056768, 2113536, 8, 16, 4227072, 7397402, 8454144, 16908288, 64, 28532802, 29589592, 11625482, 12682266, 25363530, 20080658, 22194200, 26421328, 26422298, 7401538, 6344792, 31707200, 14799946, 24311888].map expand⟩
def f5 : CheapGrade.Bound := ⟨expand 8190741, [3170305, 4227092, 786688, 262661, 1583120, 6344960].map expand,8,[1, 1056768, 2113536, 4, 16, 4227072, 7397397, 262144, 524288, 256, 3956993, 5013780, 3432965, 4489749, 787205, 3696657, 5810196, 1845520, 1845781, 7401729, 6344980, 7131392, 6607621, 7928080].map expand⟩
def f6 : CheapGrade.Bound := ⟨expand 27209379, [1056771, 25362464, 786560, 262689, 8455298, 18491392].map expand,8,[1, 2, 1056768, 32, 8454144, 16908288, 26419235, 262144, 128, 524288, 1843331, 26149024, 1319459, 25625121, 787105, 9512067, 25363618, 9241730, 8717987, 18491395, 26945568, 18753664, 18754081, 26946690].map expand⟩
def f7 : CheapGrade.Bound := ⟨expand 29327331, [3170307, 25362528, 786816, 8455298, 18491392, 2117952].map expand,10,[2, 1056768, 2113536, 8454144, 16908288, 64, 28532835, 128, 524288, 256, 3957123, 26149344, 11625603, 25363682, 9241986, 20604931, 26945632, 18753920, 26946690, 3174723, 27480416, 2904512, 10573250, 20609344].map expand⟩
def f8 : CheapGrade.Bound := ⟨expand 29064642, [3170306, 25362496, 524672, 8455298, 18491392, 2117952].map expand,8,[2, 1056768, 2113536, 8454144, 16908288, 64, 28532802, 128, 524288, 256, 3694978, 25887168, 11625602, 25363650, 8979842, 20604930, 26945600, 18491776, 26946690, 3174722, 27480384, 2642368, 10573250, 20609344].map expand⟩
def facts : List CheapGrade.Bound := [f0,f1,f2,f3,f4,f5,f6,f7,f8]
end TopGrade

namespace SharedProbe
open SignedMemo
abbrev Check := (Nat → State) → (Nat → Nat) → Nat → Nat → Nat → List Nat → Bool
def Valid (ck : Check) : Prop := ∀ {bank place size k t ws}, ws.Nodup →
  (∀ i<size, (bank i).1=k → (bank i).2.1=t → ∀ j≤k, ¬LiveWord (lcMask 156) (lcGoal 156) j t (bank i).2.2.toFinset) →
  ck bank place size k t ws=true → ∀ j≤k, ¬LiveWord (lcMask 156) (lcGoal 156) j t ws.toFinset
def one (ck : Check) (bank : Nat → State) (place : Nat → Nat) (size i : Nat) :=
  let st := bank i
  let ws := st.2.2
  let t := st.2.1
  let go := fun u xs => !ck bank place size (st.1-1) u xs
  decide ws.Nodup && !ws.contains (lcGoal 156) &&
    !(decide (0<t) && ws.any (fun a => lcUnary 156 ws a (go (t-1)))) &&
    !(ws.any (fun a => ws.any (fun b => decide (a<b) &&
      (lcBin 156 ws a b (a &&& b) (go t) || lcBin 156 ws a b (a ||| b) (go t)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem sound {ck : Check} (ready : Valid ck) {bank place size}
    (all : ∀ i<size, one ck bank place size i = true) :
    ∀ k i, i<size → (bank i).1 = k → ∀ j≤k, ¬LiveWord (lcMask 156) (lcGoal 156) j (bank i).2.1 (bank i).2.2.toFinset := by
  intro k
  induction k with
  | zero =>
    intro i hi eq j hj live
    have ej : j = 0 := by omega
    subst j
    have hit := all i hi
    simp only [one,Bool.and_eq_true,Bool.not_eq_true'] at hit
    obtain ⟨_,fs,_⟩ := live
    exact (show lcGoal 156 ∉ (bank i).2.2 by simpa using hit.1.1.2)
      (List.mem_toFinset.mp (fs ▸ Finset.mem_singleton_self _))
  | succ k ih =>
    intro i hi eq j hj live
    have hit := all i hi
    simp only [one,Bool.and_eq_true,Bool.not_eq_true'] at hit
    cases j with
    | zero =>
      obtain ⟨_,fs,_⟩ := live
      exact (show lcGoal 156 ∉ (bank i).2.2 by simpa using hit.1.1.2)
        (List.mem_toFinset.mp (fs ▸ Finset.mem_singleton_self _))
    | succ j =>
      have nd : (bank i).2.2.Nodup := of_decide_eq_true hit.1.1.1
      let go := fun t xs => !ck bank place size ((bank i).1-1) t xs
      have cont {t : Nat} {v : List Nat} (vn : v.Nodup)
          (lv : LiveWord (lcMask 156) (lcGoal 156) j t v.toFinset) : go t v = true := by
        simp only [go,Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro p
        rw [eq,Nat.add_one_sub_one] at p
        exact ready vn (fun a ha e et => et ▸ ih a ha e) p j (by omega) lv
      rcases live with ⟨u,U,a,te,fs,_,fresh,tail⟩ | ⟨U,a,b,d,fs,_,_,ab,fresh,tail⟩
      · have am : a ∈ (bank i).2.2 := List.mem_toFinset.mp (by rw [fs]; simp)
        have absent : a ^^^ lcMask 156 ∉ (bank i).2.2 := by
          intro ab
          exact fresh (fs ▸ (Nat.xor_comm a (lcMask 156) ▸ List.mem_toFinset.mpr ab))
        have pz : properWord (lcMask 156) (a ^^^ lcMask 156) := by
          rw [Nat.xor_comm]
          exact liveWordProper tail _ (Finset.mem_insert_self ..)
        have un := lcUnary_pos (n:=156) (check:=go ((bank i).2.1-1)) nd fs (lcFresh_of pz absent) absent (by
          intro xs xn eqs
          apply cont xn
          simpa [eqs,te,Nat.xor_comm a (lcMask 156)] using tail)
        have some : ((bank i).2.2.any (fun w => lcUnary 156 (bank i).2.2 w (go ((bank i).2.1-1))))=true := List.any_eq_true.mpr ⟨a,am,un⟩
        have pos : 0<(bank i).2.1 := by omega
        exact Bool.noConfusion ((Bool.and_eq_true_iff.mpr ⟨decide_eq_true pos,some⟩).symm.trans hit.1.2)
      · have p := liveWordProper tail _ (Finset.mem_insert_self ..)
        have found := lcBinary_moves (check := go (bank i).2.1) nd ab fs p (fs ▸ fresh) (by
          intro v vn ve
          apply cont vn
          exact ve ▸ tail)
        exact Bool.noConfusion (found.symm.trans hit.2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem floor {ck : Check} (ready : Valid ck) {fuel ut : Nat} {pins : List Nat}
    (masked : ∀ w∈pins, Masked (lcMask 156) w) (nd : pins.Nodup)
    (bank : Nat → SignedMemo.State) (slot : Nat→Nat) (N : Nat)
    (good : ∀ i<N, one ck bank slot N i = true)
    (closed : ∀ t≤ut, ∀ i<2^pins.length, ck bank slot N fuel t (rootWords pins i)=true) :
    Grade.Floor (lcMask 156) pins (lcGoal 156) (fuel+1) ut := by
  intro k t ht h
  by_contra! small
  have all : ∀ w ∈ insert 0 (insert (lcMask 156) pins.toFinset), Masked (lcMask 156) w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hs
    · simp [Masked]
    rcases Finset.mem_insert.mp hs with rfl|hp
    · simp [Masked]
    · exact masked w (List.mem_toFinset.mp hp)
  have pr : properWord (lcMask 156) (lcGoal 156) := by unfold properWord; decide +kernel
  obtain ⟨j,hj,u,hu,S,sub,live⟩ := Grade.compress pr all h
  have ss : S ⊆ pins.toFinset := by
    intro w hw
    rcases Finset.mem_insert.mp (sub hw) with z|next
    · exact ((liveWordProper live w hw).1 z).elim
    rcases Finset.mem_insert.mp next with z|included
    · exact ((liveWordProper live w hw).2 z).elim
    exact included
  obtain ⟨i,li,eq⟩ := rootToken pins S
  rw [Finset.inter_eq_right.mpr ss] at eq
  exact ready ((rootWordSublist pins i).nodup nd)
    (fun p hp ep et => et ▸ sound ready good fuel p hp ep)
    (closed u (by omega) i li) j (by omega) (eq.symm ▸ live)
def row (ck : Check) (bank : Nat → SignedMemo.State) (place : Nat → Nat) (N i a : Nat) : Bool :=
  let st := bank i
  let ws := st.2.2
  let t := st.2.1
  let go := fun u xs => !ck bank place N (st.1-1) u xs
  decide ws.Nodup && !ws.contains (lcGoal 156) && decide (ws.length≤12) &&
  match ws[a]? with
  | none => true
  | some wa => !(decide (0<t) && lcUnary 156 ws wa (go (t-1))) &&
    !(ws.any (fun wb => decide (wa<wb) &&
      (lcBin 156 ws wa wb (wa &&& wb) (go t) || lcBin 156 ws wa wb (wa ||| wb) (go t))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rows {bank place N i} (proved : ∀ a<12, row ck bank place N i a=true) :
    one ck bank place N i=true := by
  have base := proved 0 (by decide)
  simp only [row,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at base
  have len := base.1.2
  simp only [one,Bool.and_eq_true,Bool.not_eq_true']
  refine ⟨⟨⟨decide_eq_true base.1.1.1,base.1.1.2⟩,Bool.eq_false_iff.mpr ?_⟩,Bool.eq_false_iff.mpr ?_⟩
  · intro unary
    obtain ⟨pos,h⟩ := Bool.and_eq_true_iff.mp unary
    obtain ⟨w,wm,v⟩ := List.any_eq_true.mp h
    obtain ⟨a,eq⟩ := List.mem_iff_getElem?.mp wm
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp eq
    have cut := proved a (by omega)
    simp [row,eq,pos,v] at cut
  · intro binary
    obtain ⟨w,wm,rest⟩ := List.any_eq_true.mp binary
    obtain ⟨a,wa⟩ := List.mem_iff_getElem?.mp wm
    obtain ⟨la,_⟩ := List.getElem?_eq_some_iff.mp wa
    have cut := proved a (by omega)
    simp only [row,wa,rest,Bool.not_true,Bool.and_false] at cut
    contradiction
def piece (ck : Check) (bank : Nat → SignedMemo.State) (place : Nat → Nat) (N i a b : Nat) : Bool :=
  let st := bank i
  let ws := st.2.2
  let t := st.2.1
  let go := fun u xs => !ck bank place N (st.1-1) u xs
  decide ws.Nodup && !ws.contains (lcGoal 156) && decide (ws.length≤12) &&
  match ws[a]? with
  | none => true
  | some wa => !(decide (b=0) && decide (0<t) && lcUnary 156 ws wa (go (t-1))) &&
    match ws[b]? with
    | none => true
    | some wb => !(decide (wa<wb) &&
      (lcBin 156 ws wa wb (wa &&& wb) (go t) || lcBin 156 ws wa wb (wa ||| wb) (go t)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem pieces {bank place N i} (proved : ∀ a<12, ∀ b<12, piece ck bank place N i a b=true) :
    one ck bank place N i=true := by
  have base := proved 0 (by decide) 0 (by decide)
  simp only [piece,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at base
  have len := base.1.2
  simp only [one,Bool.and_eq_true,Bool.not_eq_true']
  refine ⟨⟨⟨decide_eq_true base.1.1.1,base.1.1.2⟩,Bool.eq_false_iff.mpr ?_⟩,Bool.eq_false_iff.mpr ?_⟩
  · intro unary
    obtain ⟨pos,h⟩ := Bool.and_eq_true_iff.mp unary
    obtain ⟨w,wm,v⟩ := List.any_eq_true.mp h
    obtain ⟨a,eq⟩ := List.mem_iff_getElem?.mp wm
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp eq
    have cut := proved a (by omega) 0 (by decide)
    simp [piece,eq,pos,v] at cut
  · intro binary
    obtain ⟨w,wm,rest⟩ := List.any_eq_true.mp binary
    obtain ⟨z,zm,v⟩ := List.any_eq_true.mp rest
    obtain ⟨a,wa⟩ := List.mem_iff_getElem?.mp wm
    obtain ⟨b,wb⟩ := List.mem_iff_getElem?.mp zm
    obtain ⟨la,_⟩ := List.getElem?_eq_some_iff.mp wa
    obtain ⟨lb,_⟩ := List.getElem?_eq_some_iff.mp wb
    have cut := proved a (by omega) b (by omega)
    simp only [piece,wa,wb,v,Bool.not_true,Bool.and_false] at cut
    contradiction
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rowBlock {bank place N i} (h : treeBlock 0 12 (row ck bank place N i)=true) :
    treeBlock i 1 (one ck bank place N)=true := by
  change (one ck bank place N i && true)=true
  exact Bool.and_eq_true_iff.mpr ⟨rows (fun x hx => treeBlock_at h (i:=x) (Nat.zero_le _) hx),rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem pairBlock {bank place N i} (h : treeBlock 0 144 (fun j => piece ck bank place N i (j/12) (j % 12))=true) :
    treeBlock i 1 (one ck bank place N)=true := by
  change (one ck bank place N i && true)=true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨pieces (fun a ha b hb => ?_),rfl⟩
  have p := treeBlock_at h (i:=12*a+b) (Nat.zero_le _) (by omega)
  simpa only [show (12*a+b)/12=a by omega,show (12*a+b) % 12=b by omega] using p
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem blockOfAll {a n : Nat} {f : Nat→Bool} (h : ∀ i : Nat, a ≤ i → i < a + n → f i = true) :
    treeBlock a n f = true := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    change (f a && treeBlock (a+1) k f)=true
    exact Bool.and_eq_true_iff.mpr ⟨h a le_rfl (by omega),ih (fun x lo hi => h x (by omega) (by omega))⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rowChunk {bank place N a n}
    (h : treeBlock 0 (n*12) (fun j => row ck bank place N (a+j/12) (j % 12)) = true) :
    treeBlock a n (one ck bank place N)=true := by
  apply blockOfAll
  intro i il ir
  apply rows
  intro b hb
  have s := treeBlock_at h (i:=(i-a)*12+b) (Nat.zero_le _) (by omega)
  simpa only [show a+((i-a)*12+b)/12=i by omega,show ((i-a)*12+b) % 12=b by omega] using s
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem pairChunk {bank place N a n}
    (h : treeBlock 0 (n*144) (fun j => piece ck bank place N (a+j/144) ((j/12) % 12) (j % 12)) = true) :
    treeBlock a n (one ck bank place N)=true := by
  apply blockOfAll
  intro i il ir
  apply pieces
  intro x hx y hy
  have s := treeBlock_at h (i:=(i-a)*144+x*12+y) (Nat.zero_le _) (by omega)
  simpa only [show a+((i-a)*144+x*12+y)/144=i by omega,
    show (((i-a)*144+x*12+y)/12) % 12=x by omega,show ((i-a)*144+x*12+y) % 12=y by omega] using s
end SharedProbe

namespace CheapProbe
open SignedMemo
def search (facts : List CheapGrade.Bound) (k t : Nat) (ws : List Nat) :=
  CutFast.lcUFast 156 (fun _ fuel n v => CutFast.forcedOK fuel n v && CheapGrade.allow 1 facts fuel n v) k t [] ws
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem searchSound {facts : List CheapGrade.Bound} (ready : CheapGrade.Ready (lcMask 156) (lcGoal 156) 1 facts)
    {k t j : Nat} {ws : List Nat} (nd : ws.Nodup) (v : LiveWord (lcMask 156) (lcGoal 156) j t ws.toFinset) (small : j≤k) :
    search facts k t ws=true := by
  exact CutFast.lcUSearchToUFast (CutFast.lcUSearchSound (fun _ {_ _ _ _} xn lv cap =>
    Bool.and_eq_true_iff.mpr ⟨CutFast.forcedOKLive xn lv cap, CheapGrade.allowed ready xn lv cap⟩) [] nd v small)
def passes (facts : List CheapGrade.Bound) (bank : Nat → State) (place : Nat → Nat) (size k t : Nat) (ws : List Nat) :=
  SignedMemo.passes bank place size k t ws || !(CheapGrade.allow 1 facts k t ws) || !(search facts k t ws)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem passSound {facts : List CheapGrade.Bound} (ready : CheapGrade.Ready (lcMask 156) (lcGoal 156) 1 facts) {bank place size k t ws} (nd : ws.Nodup)
    (ref : ∀ i<size, (bank i).1=k → (bank i).2.1=t → ∀ j≤k, ¬LiveWord (lcMask 156) (lcGoal 156) j t (bank i).2.2.toFinset)
    (pass : passes facts bank place size k t ws = true) :
    ∀ j≤k, ¬LiveWord (lcMask 156) (lcGoal 156) j t ws.toFinset := by
  intro j le run
  have no := CheapGrade.allowed ready nd run le
  have ok := searchSound ready nd run le
  simp only [passes,no,ok,Bool.not_true,Bool.or_false] at pass
  exact SignedMemo.passSound nd ref pass j le run
abbrev one (facts : List CheapGrade.Bound) := SharedProbe.one (passes facts)
abbrev row (facts : List CheapGrade.Bound) := SharedProbe.row (passes facts)
abbrev piece (facts : List CheapGrade.Bound) := SharedProbe.piece (passes facts)
theorem valid {facts} (ready : CheapGrade.Ready (lcMask 156) (lcGoal 156) 1 facts) : SharedProbe.Valid (passes facts) :=
  fun nd ref hit => passSound ready nd ref hit
theorem floor {facts : List CheapGrade.Bound} (ready : CheapGrade.Ready (lcMask 156) (lcGoal 156) 1 facts) {fuel ut : Nat} {pins : List Nat}
    (masked : ∀ w∈pins, Masked (lcMask 156) w) (nd : pins.Nodup)
    (bank : Nat → SignedMemo.State) (slot : Nat→Nat) (N : Nat)
    (good : ∀ i<N, one facts bank slot N i = true)
    (closed : ∀ t≤ut, ∀ i<2^pins.length, passes facts bank slot N fuel t (rootWords pins i)=true) :
    Grade.Floor (lcMask 156) pins (lcGoal 156) (fuel+1) ut :=
  SharedProbe.floor (valid ready) masked nd bank slot N good closed
theorem rowChunk {bank place N a n}
    (h : treeBlock 0 (n*12) (fun j => row facts bank place N (a+j/12) (j % 12)) = true) :
    treeBlock a n (one facts bank place N)=true :=
  SharedProbe.rowChunk h
theorem pairChunk {bank place N a n}
    (h : treeBlock 0 (n*144) (fun j => piece facts bank place N (a+j/144) ((j/12) % 12) (j % 12)) = true) :
    treeBlock a n (one facts bank place N)=true :=
  SharedProbe.pairChunk h
end CheapProbe

namespace Joint162
def spread4 (q : Nat) := ((q&&&1) ||| ((q&&&2)<<<11) ||| ((q&&&4)<<<22) ||| ((q&&&8)<<<33))
def expand (w : Nat) :=
  let v := spread4 w ||| (spread4 (w>>>4)<<<48) ||| (spread4 (w>>>8)<<<96) ||| (((w>>>12)&&&1)<<<144)
  (v*4095) ||| ((((w>>>13)*((2^156-1)/4095)))<<<156)
def f0 : CheapGrade.Bound := ⟨expand 32488919, [535555,6393860,25559056,8524869,2132114,21831936].map expand,8,[1025,2050,532480,4100,2129920,4259840,6929415,8519680,16,17039360,26094611,31952916,9059399,14914629,25564245,2665619,6396054,27691154,10656983,21835011,23965956,30351632,30356805,23964050].map expand⟩
def back0 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([24,36,159,158,36,36,36,36,36,36,0,36,156,12,36,160,36,161,48,36,72,36,96,84,36] : List Nat).getD i.val 36)
theorem f0Good : Grade.Floor f0.mask f0.pins ((lcGoal 156) &&& f0.mask) f0.lower 1 := by
  apply Grade.relabelSupply back0 gc14070797s429Raw <;> decide +kernel
def f1 : CheapGrade.Bound := ⟨expand 25029562, [1599490,6389768,17039408,2132114,21831936,1065512].map expand,8,[2050,532480,1064960,2129920,4259840,8,7989258,16,17039360,32,18638898,23429176,3729554,6391962,19171506,22898946,23961864,21831984,23964050,1600042,7455272,18104888,3197626,22897448].map expand⟩
def back1 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([12,0,156,157,0,0,0,0,0,0,48,0,161,60,0,158,0,159,36,0,84,0,96,108,0] : List Nat).getD i.val 0)
theorem f1Good : Grade.Floor f1.mask f1.pins ((lcGoal 156) &&& f1.mask) f1.lower 1 := by
  apply Grade.relabelSupply back1 gc14070797s429Raw <;> decide +kernel
def f2 : CheapGrade.Bound := ⟨expand 31422317, [1598465,4263948,25559072,8524869,21831936,1065512].map expand,8,[1025,532480,1064960,4100,4259840,8,5862413,8519680,17039360,32,27157537,29823020,10122309,12784717,25564261,22897921,21836044,30351648,30356805,1599017,5329452,26624552,9590381,22897448].map expand⟩
def back2 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([0,12,156,157,12,12,12,12,12,12,24,12,159,36,12,160,12,161,60,12,72,12,96,108,12] : List Nat).getD i.val 12)
theorem f2Good : Grade.Floor f2.mask f2.pins ((lcGoal 156) &&& f2.mask) f2.lower 1 := by
  apply Grade.relabelSupply back2 gc14070797s429Raw <;> decide +kernel
def facts : List CheapGrade.Bound := [f0,f1,f2]
theorem ready : CheapGrade.Ready (lcMask 156) (lcGoal 156) 1 facts := by
  intro f hf
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact ⟨f0Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f1Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f2Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
def good := CheapGrade.allow 1 facts
theorem valid : WalkGuard.Admissible good := fun nd lv cap => CheapGrade.allowed ready nd lv cap
end Joint162

namespace Group162
def pins : List Nat := ([1600515,6393868,25559088,8524869,2132114,21831936,1065512] : List Nat).map RawLookup.word
def data : RawLookup.Data := ⟨103,29,64,#[0x33f6fba7a00d28,0xb09006028162880,0xba408980000527,0x18d1e552c2f601c,0xbaec407c4b1d904,0x168f04c43002c97,0xc08ab5bd19328d2,0x840023a825e1f4d,0x3f6ac00c0bf2440,0xe1ca2390025ed,150154],#[4,11,19,1,3,13,4,3,0,0,0,3,1,1,48,17,2,4,0,0,0,1,1,9,15,3,1,0,2],#[#[7129,4764375,0,6073047,64472,55256,2971031,2684119,174040,0,0,6048471,87512,15320,6056535,0,63320,0,4043479,2128151,6097047,3437399,0,0,0,4790679,191192,162264,5556119,7531223,195070102,0],#[3781527,6097303,191448,7138135,6040279,154584,3494359,55192,6465239,30552,31640,2144663,138200,63192,0,2152855,56024,2431255,5044567,7105367,3233111,0,63448,7145879,6105,2955671,2675927,31704,56280,6744663,5314967,6163159],#[5588439,72152,5011799,64344,48088,6187223,224216,6482647,30680,224200854,144344,4207511,5612503,0,0,2120087,0,146392,6081239,111576,0,64216,0,7234007,3470167,6097111,5531543,5941079,23512,0,30616,31576],#[6089303,72088,2160919,0,55000,56216,2111895]],32,128,#[0,532480,4259840,7994383,9584640,17039360,27159603,31952956,10124359,16514127,25564277,27163767,31954045,6396062,7994527,31955134,22899971,23965964,30351664,30356805,31423815,1601067,7994927,26624568,27160123,33018428,27164287,22897448,31417144],pins⟩
def places (i : Fin 312) : Fin 312 := Fin.ofNat _ (if i.val<156 then
    ([0,1,10,13,16,18,20,21,22,23] : List Nat).getD ((i.val/12) % 10) 0
  else ([2,3,11,12,15,17] : List Nat).getD ((i.val % 12) % 6) 0)
def nodes := RawLookup.check Joint162.good data
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b0 : treeBlock 0 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b42 : treeBlock 42 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b84 : treeBlock 84 19 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
theorem verified : treeBlock 0 103 nodes=true := (@treeBlock_merge 0 84 19 nodes (@treeBlock_merge 0 42 42 nodes b0 b42) b84)
def seqS365 : List Nat := ([1600515,6393868,25559088,8524869,2132114,1065512] : List Nat).map RawLookup.word
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rawFloorS365 : Grade.Floor 16235535 [15,15360,491520,1082369,2164738,8658952] 16065539 10 1 := by
  have f := RawLookup.lower (d:=data) (fuel:=9) (ut:=1) (pins:=seqS365) Joint162.valid (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
  exact Grade.floorRelabel places f (by decide +kernel) (by decide +kernel) (by decide +kernel)
def seqS429 : List Nat := ([1600515,6393868,25559088,8524869,21831936,1065512] : List Nat).map RawLookup.word
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rawFloorS429 : Grade.Floor 16235535 [15,15360,491520,1082369,4329476,8658952] 16065539 10 1 := by
  have f := RawLookup.lower (d:=data) (fuel:=9) (ut:=1) (pins:=seqS429) Joint162.valid (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
  exact Grade.floorRelabel places f (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem closes879 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 879).toFinset) : False := by
  have low := Grade.atRoot rawFloorS365 live (by decide +kernel) (by unfold maskedFlat; decide +kernel) (by decide +kernel)
  have flat : (flatSet 16235535 (rootWords full123883Raw 879).toFinset).card = 2 := by decide +kernel
  omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem closes943 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 943).toFinset) : False := by
  have low := Grade.atRoot rawFloorS429 live (by decide +kernel) (by unfold maskedFlat; decide +kernel) (by decide +kernel)
  have flat : (flatSet 16235535 (rootWords full123883Raw 943).toFinset).card = 2 := by decide +kernel
  omega
end Group162

namespace Minor16235535w365p10
theorem closes879 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 879).toFinset) : False := Group162.closes879 cap live
theorem rawFloor : Grade.Floor 16235535 [15,15360,491520,1082369,2164738,8658952] 16065539 10 1 := Group162.rawFloorS365
end Minor16235535w365p10
namespace Minor16235535w429p10
theorem closes943 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 943).toFinset) : False := Group162.closes943 cap live
theorem rawFloor : Grade.Floor 16235535 [15,15360,491520,1082369,4329476,8658952] 16065539 10 1 := Group162.rawFloorS429
end Minor16235535w429p10

namespace TopIso
def lift (ls : List Nat) (i : Fin 312) : Fin 312 := Fin.ofNat _ (ls.getD i.val 30)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem transfer {m g m' g' l t : Nat} {ps dst : List Nat} (f : Fin 312 → Fin 312)
    (don : Grade.Floor m' dst g' l t) (mm : relabel f m=m') (gg : relabel f g=g')
    (pi : ps.toFinset.image (relabel f) ⊆ dst.toFinset) : Grade.Floor m ps g l t := by
  intro n u hu gen
  have h := Grade.mapBuild f gen
  rw [mm,gg,Finset.image_insert,Finset.image_insert,relabelZero,mm] at h
  apply don n u hu (Grade.monotone (fun x hx => ?_) le_rfl h)
  simp only [Finset.mem_insert] at hx ⊢
  exact hx.imp_right (fun v => v.imp_right (fun p => pi p))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem d14057901s427 : Grade.Floor 14057901 [13, 416, 425984, 1081377, 4325508, 8651016] 13893793 8 1 := by
  apply transfer (lift [30, 0, 2, 3, 30, 30, 5, 7, 8, 30, 30, 15, 17, 18, 30, 30, 30, 30, 30, 30, 30, 20, 22, 23, 30]) gc14694862s455Raw <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem d7576583s237 : Grade.Floor 7576583 [7, 7168, 229376, 1082369, 2164738, 4329476] 7406595 8 1 := by
  apply transfer (lift [10, 30, 12, 11, 30, 30, 30, 30, 30, 30, 0, 30, 2, 1, 30, 15, 30, 17, 16, 30, 20, 30, 22, 21, 30]) gc14070797s429Raw <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem d16235535s461 : Grade.Floor 16235535 [15, 15360, 491520, 2164738, 4329476, 8658952] 16065539 10 1 := by
  apply transfer (lift [1, 0, 2, 3, 30, 30, 30, 30, 30, 30, 16, 15, 17, 18, 30, 11, 10, 12, 13, 30, 21, 20, 22, 23, 30]) Minor16235535w429p10.rawFloor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem d15153166s461 : Grade.Floor 15153166 [14, 14336, 458752, 2164738, 4329476, 8658952] 15015938 8 1 := by
  apply transfer (lift [1, 30, 2, 3, 30, 30, 30, 30, 30, 30, 16, 30, 17, 18, 30, 11, 30, 12, 13, 30, 21, 30, 22, 23, 30]) gc14070797s429Raw <;> decide +kernel
end TopIso

namespace TopGrade
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f0Good : Grade.Floor f0.mask f0.pins ((lcGoal 156) &&& f0.mask) f0.lower 1 := by
  exact Grade.floorRelabel (back 12) gc14057901s171Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f1Good : Grade.Floor f1.mask f1.pins ((lcGoal 156) &&& f1.mask) f1.lower 1 := by
  exact Grade.floorRelabel (back 24) Minor16235535w429p10.rawFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f2Good : Grade.Floor f2.mask f2.pins ((lcGoal 156) &&& f2.mask) f2.lower 1 := by
  exact Grade.floorRelabel (back 24) Minor16235535w365p10.rawFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f3Good : Grade.Floor f3.mask f3.pins ((lcGoal 156) &&& f3.mask) f3.lower 1 := by
  exact Grade.floorRelabel (back 12) gc14070797s429Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f4Good : Grade.Floor f4.mask f4.pins ((lcGoal 156) &&& f4.mask) f4.lower 1 := by
  exact Grade.floorRelabel (back 0) gc14694862s455Raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f5Good : Grade.Floor f5.mask f5.pins ((lcGoal 156) &&& f5.mask) f5.lower 1 := by
  exact Grade.floorRelabel (back 12) TopIso.d14057901s427 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f6Good : Grade.Floor f6.mask f6.pins ((lcGoal 156) &&& f6.mask) f6.lower 1 := by
  exact Grade.floorRelabel (back 24) TopIso.d7576583s237 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f7Good : Grade.Floor f7.mask f7.pins ((lcGoal 156) &&& f7.mask) f7.lower 1 := by
  exact Grade.floorRelabel (back 24) TopIso.d16235535s461 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem f8Good : Grade.Floor f8.mask f8.pins ((lcGoal 156) &&& f8.mask) f8.lower 1 := by
  exact Grade.floorRelabel (back 0) TopIso.d15153166s461 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ready : CheapGrade.Ready (lcMask 156) (lcGoal 156) 1 facts := by
  intro f hf
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨f0Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f1Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f2Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f3Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f4Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f5Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f6Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f7Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f8Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
end TopGrade

namespace TopGuard
def good := CheapGrade.allow 1 TopGrade.facts
theorem valid : WalkGuard.Admissible good := fun nd live cap => CheapGrade.allowed TopGrade.ready nd live cap
end TopGuard

namespace Group1007
def pins : List Nat := ([3170307,4227100,25362528,786816,262693,8455306,18491408,6345024] : List Nat).map RawLookup.word
def data : RawLookup.Data := ⟨307,67,64,#[0x7354e9f1d151027,0xaaf034640680d23,0x8fc00ab4e41801d,0x2a000a00162101,0x8c0fc0eabab5fc0,0x8c87ad035db3004,0x58c4349d5595cde,0xa73d8dbb99c18d3,0x33a6445cdfbbffb,0x8f1c73569d64c92,0x1d504e40b9c698a,0xd29356a7e018cf3,0x6b7d04015548ef8,0x98beb60fba454a9,5989960599456683,0xa0e3e9ab9cd8316,0x5b6629334277a04,0x90bd0091e3009ba,0x8e2c8a16c0266b4,0xe80eaeb6de37038,0x7d248c026e0c000,0xb897a8000bcae97,0x38064f01a8e102e,0x56ff4000f02d000,0xdc000045d2f1740,0x8a0f77aca7c0cc0,0x500e6348500e033,0x96b00001b01f351,0xecc033d80ad0030,5233606643158603,1544245575725],#[3,1,1,67,0,2,26,11,0,16,2,21,25,14,0,8,1,8,19,0,47,1,24,5,48,8,110,0,0,38,5,6,0,7,15,1,24,16,32,31,1,0,18,11,0,2,58,17,25,24,0,0,48,21,0,17,0,7,3,3,0,6,8,9,4,6,18],#[#[2372032855,0,23424856,548567,37132631,33918552,2376436055,7404888,37084503,456665,516057,10517336,0,376665,0,33611352,162777,0,22199128,34002648,360409,0,15755160,28718040,25541464,15938264,2170803735,0,23328536,36183768,15791960,15759256],#[32729,10582616,0,33922648,0,0,23178583,0,0,33902296,48984,15889368,33906392,473048,0,22280088,0,36756824,33660119,0,98009,114136,23146071,0,1485859607,2170803799,10598743,2164282967,2150653463,28488536,16807768,23097176],#[292696,16937816,37148120,22296408,36854232,13794008,10566231,33838679,81624,25537368,9468824,2371898711,10513240,356313,372569,15824600,28633,16346,24145687,12647000,532185,36167384,20182488,10615128,36724184,2359318871,499672,37068120,31628119,37051864,16889175,33676504],#[15905560,43360088,308697,15808151,9534104,16873048,31821655,9501464,36789464,195416,39312856,33954520,25424792,130521,408537,43440088,15840663,39378392,22146520,15857048,32562968,23280216,23324504,16856663,28472216,23194968,22195032,3178264,12614360,33822296,40377560,31709079],#[2170799703,77528,22292312,9464728,31725399,31611799,9501528,33806040,18085656,16905560,37064024,5307928,495576,16803672,32853912,33805976,259993,36773079,15857112,2358270359,23328600,0,179033,28472280,9517719,11696920,22182808,32563032,6356247,110040,37047768,36886871],#[2165560855,43162456,45669848,2169523863,243672,22113944,28713944,2170706519,23231256,679897,5307992,613848,0,2371000663,2169771607,19083480,0,564952,37099992,24489816,4259351,228056,33939031,0,1492284183,31514391,43391960,211673,30843735,9534168,18937176,0],#[276313,27638616,2351979799,2372130135,3174168,260057,0,7404824,0,2178254423,15905624,43243416,25441112,0,21132184,9550231,1419799319,17856279,581081,12712152,21230488,40426712,22048664,27671384,28374872,30783320,43259736,36870488,25424856,0,19034584,23227224],#[11565847,0,18904536,424920,0,2372032791,0,0,43146136,0,23231320,0,0,33708760,11598680,32853976,0,597463,388952,2360498455,393048,27634520,0,0,0,9566680,0,1492150039,0,2170572375,325080,33578712],#[28686168,13793944,18969816,23162456,1426089751,0,16937752,0,441176,36951512,44572376,34035287,0,22130071,15889304,2163234455,22097559,0,162713,0,0,0,20182424,22114008,31805335,0,28682072,489304,0,7437528,36854168,0],#[23377240,2372028759,65369,17889112,0,30779224,0,0,25230168,22146456,32870232,0,15791896,0,2370850199,41425624,30865240,42522072,146392]],64,256,#[0,1056768,5283868,7397407,26419296,28532835,1843584,3957123,1319461,3432999,4489789,7660095,25625189,28795495,9512074,11625611,12682398,15852703,9241994,12412299,11888303,20604947,22718492,24832031,18754101,20867639,22981181,26946714,29060251,31173790,7401792,7401795,31707488,32764256,32764259,7131584,8188352,8188355,32494048,31970149,15586762,24836432,33290608,25098704],pins⟩
def places (i : Fin 312) : Fin 312 := Fin.ofNat _ (if i.val<156 then
    ([0,1,5,6,7,10,13,16,18,20,21,22,23] : List Nat).getD ((i.val/12) % 13) 0
  else ([2,3,8,11,12,15,17] : List Nat).getD ((i.val % 12) % 7) 0)
def nodes := RawLookup.check TopGuard.good data
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b0 : treeBlock 0 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b42 : treeBlock 42 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b84 : treeBlock 84 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b126 : treeBlock 126 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b168 : treeBlock 168 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b210 : treeBlock 210 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b252 : treeBlock 252 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b294 : treeBlock 294 13 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
theorem verified : treeBlock 0 307 nodes=true := (@treeBlock_merge 0 168 139 nodes (@treeBlock_merge 0 84 84 nodes (@treeBlock_merge 0 42 42 nodes b0 b42) (@treeBlock_merge 84 42 42 nodes b84 b126)) (@treeBlock_merge 168 84 55 nodes (@treeBlock_merge 168 42 42 nodes b168 b210) (@treeBlock_merge 252 42 13 nodes b252 b294)))
def seqS495 : List Nat := ([3170307,4227100,25362528,786816,262693,8455306,18491408,6345024] : List Nat).map RawLookup.word
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rawFloorS495 : Grade.Floor 16236015 [15,480,15360,491520,1082401,2164802,4329604,8659208] 16065763 11 1 := by
  have f := RawLookup.lower (d:=data) (fuel:=10) (ut:=1) (pins:=seqS495) TopGuard.valid (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
  exact Grade.floorRelabel places f (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem closes1007 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 1007).toFinset) : False := by
  have low := Grade.atRoot rawFloorS495 live (by decide +kernel) (by unfold maskedFlat; decide +kernel) (by decide +kernel)
  have flat : (flatSet 16236015 (rootWords full123883Raw 1007).toFinset).card = 1 := by decide +kernel
  omega
end Group1007

namespace TP16236015c10w495p5
theorem closes1007 {k : Nat} (cap : k≤11) (live : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 1007).toFinset) : False := Group1007.closes1007 cap live
end TP16236015c10w495p5

namespace TightProject
def vis (m : Nat) (S : Finset Nat) := ((visibleWords m S).erase 0).erase m
set_option maxHeartbeats 0 in
theorem viIns (m a : Nat) (S : Finset Nat) : vis m (insert a S) =
    if maskedFlat m a then vis m S else insert (a &&& m) (vis m S) := by
  ext w
  by_cases h : maskedFlat m a
  · rcases h with h|h <;> simp [vis,prIns,maskedFlat,h] ; tauto
  · simp [vis,prIns,h]
    have ha : a &&& m ≠ 0 ∧ a &&& m ≠ m := by simpa [maskedFlat,not_or] using h
    grind
set_option maxHeartbeats 0 in
theorem countIns (m a : Nat) (s : Finset Nat) (nf : ¬ maskedFlat m a) :
    (flatSet m (insert a s)).card = (flatSet m s).card := by
  simp [flatSet,Finset.filter_insert,nf]
set_option maxHeartbeats 0 in
theorem psIns (m a : Nat) (s : Finset Nat) : projectedStock m (insert a s) =
    insert (a &&& m) (projectedStock m s) := by
  simp [projectedStock,prIns,Finset.insert_comm]
set_option maxHeartbeats 0 in
theorem vsSub (m : Nat) (s : Finset Nat) : vis m s ⊆ projectedStock m s := by
  intro x hx
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2)
def tight (m g k t : Nat) (s : Finset Nat) := ∀ n, Grade.build m (g &&& m) n t (projectedStock m s) →
    k ≤ n + (flatSet m s).card
set_option maxHeartbeats 0 in
theorem transfer {mask g k t S} (run : LiveWord mask g k t S)
    (m : Nat) (sub : mask &&& m=m) (ng : ¬maskedFlat m g)
    (low : tight m g k t S) :
    ∃ j, j+(flatSet m S).card=k ∧ LiveWord m (g &&& m) j t (vis m S) := by
  induction run using LiveWord.ind with
  | stop hp =>
    have non : properWord m (g &&& m) := by simpa [properWord,maskedFlat,not_or] using ng
    refine ⟨0,by simp [flatSet,Finset.filter_singleton,ng],?_⟩
    simpa [vis,visibleWords,non.1,non.2,Ne.symm non.1,Ne.symm non.2] using LiveWord.stop non
  | @unary k t U a pa fresh tail ih =>
    let z := mask ^^^ a
    let old := insert a U
    let nxt := insert z U
    have hq : z &&& m = m ^^^ (a &&& m) := cofNot sub _
    have ou : projectedStock m U ⊆ projectedStock m old := by rw [show old=insert a U from rfl,psIns]; exact Finset.subset_insert ..
    have oa : a &&& m ∈ projectedStock m old := by rw [show old=insert a U from rfl,psIns]; simp
    have ok : (flatSet m old).card ≤ (flatSet m nxt).card := by
      have nz : z∉U := fun h => fresh (Finset.mem_insert_of_mem h)
      have h := flLe m a U
      change _ ≤ (flatSet m (insert z U)).card
      rw [flIns nz]
      by_cases fa : maskedFlat m a
      · have ff : maskedFlat m z := (flNot sub a).mpr fa
        simpa [ff,fa,old] using h
      · have ff : ¬maskedFlat m z := mt (flNot sub a).mp fa
        simpa [ff,fa,old] using h
    have new : z &&& m ∉ projectedStock m old := by
      intro was
      have incl : projectedStock m nxt ⊆ projectedStock m old := by
        rw [show nxt=insert z U from rfl,psIns]; exact Finset.insert_subset was ou
      obtain ⟨n,le,b⟩ := Grade.projected tail m sub ng
      have lo := low n (Grade.monotone incl (by omega) b)
      change n+(flatSet m nxt).card≤k at le
      change k+1≤n+(flatSet m old).card at lo
      omega
    have nz : ¬maskedFlat m z := by rintro (h|h) <;> apply new <;> simp [h,projectedStock]
    have na : ¬maskedFlat m a := fun h => nz ((flNot sub a).mpr h)
    have cf : (flatSet m old).card=(flatSet m nxt).card :=
      (countIns m a U na).trans (countIns m z U nz).symm
    have sc : tight m g k t nxt := by
      intro n b
      have h := low (n+1) (Or.inr (Or.inl ⟨by omega,_,oa,Grade.monotone (by
        rw [show nxt=insert z U from rfl,psIns,hq]
        exact Finset.insert_subset_insert _ ou) (by omega) b⟩))
      change k+1≤n+1+(flatSet m old).card at h
      omega
    obtain ⟨j,js,l⟩ := ih sc
    change j+(flatSet m nxt).card=k at js
    refine ⟨j+1,by change j+1+(flatSet m old).card=k+1; omega,?_⟩
    simp only [viIns,na,ite_false]
    apply LiveWord.unary (by simpa [properWord,not_or,maskedFlat] using na)
    · intro w; apply new; rw [hq,show old=insert a U from rfl,psIns]
      exact Finset.insert_subset_insert _ (vsSub m U) w
    · simpa only [viIns,nz,ite_false,hq,z] using l
  | @binary k t U a b d pa pb ne fresh tail ih =>
    let z := binWord d a b
    let old := insert a (insert b U)
    let nxt := insert z U
    have zz : z &&& m = binWord d (a &&& m) (b &&& m) := cofBinary ..
    have zn : z∉U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ou : projectedStock m U ⊆ projectedStock m old := by
      rw [show old=insert a (insert b U) from rfl,psIns,psIns]
      exact (Finset.subset_insert ..).trans (Finset.subset_insert ..)
    have oa : a &&& m ∈ projectedStock m old := by simp [old,psIns]
    have ob : b &&& m ∈ projectedStock m old := by simp [old,psIns]
    have ca := flLe m a (insert b U)
    have cb := flLe m b U
    have cz := flIns (m:=m) zn
    change (flatSet m nxt).card = _ at cz
    change (flatSet m old).card ≤ _ at ca
    have loss (was : z &&& m ∈ projectedStock m old) :
        (flatSet m nxt).card+1 ≤ (flatSet m old).card := by
      have incl : projectedStock m nxt ⊆ projectedStock m old := by
        rw [show nxt=insert z U from rfl,psIns]; exact Finset.insert_subset was ou
      obtain ⟨n,lim,pr⟩ := Grade.projected tail m sub ng
      have lo := low n (Grade.monotone incl le_rfl pr)
      change n+(flatSet m nxt).card≤k at lim
      change k+1≤n+(flatSet m old).card at lo
      omega
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have pot := simpleBin (d:=d) simple
      change z &&& m=0 ∨ z &&& m=m ∨ z &&& m=a &&& m ∨ z &&& m=b &&& m at pot
      have was : z &&& m ∈ projectedStock m old := by
        rcases pot with eq|eq|eq|eq
        · simp [eq,projectedStock]
        · simp [eq,projectedStock]
        · simpa only [eq] using oa
        · simpa only [eq] using ob
      have dx := loss was
      have card : (flatSet m old).card = (flatSet m nxt).card+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have fz : maskedFlat m z := flBoth fa fb; simp only [fz,ite_true] at cz; omega | omega
      have same : vis m old=vis m nxt := by
        change vis m (insert a (insert b U))=vis m (insert z U)
        simp only [viIns]
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b
        · have fz : maskedFlat m z := flBoth fa fb
          simp [fa,fb,fz]
        · have fz : ¬maskedFlat m z := by
            intro fz; simp only [fa,fb,fz,ite_true,ite_false] at ca cb cz; omega
          have eq : z &&& m=b &&& m := by
            rcases pot with e|e|e|e
            · exact (fz (Or.inl e)).elim
            · exact (fz (Or.inr e)).elim
            · exact (fz (by simpa only [maskedFlat,e] using fa)).elim
            · exact e
          simp [fa,fb,fz,eq]
        · have fz : ¬maskedFlat m z := by
            intro fz; simp only [fa,fb,fz,ite_true,ite_false] at ca cb cz; omega
          have eq : z &&& m=a &&& m := by
            rcases pot with e|e|e|e
            · exact (fz (Or.inl e)).elim
            · exact (fz (Or.inr e)).elim
            · exact e
            · exact (fz (by simpa only [maskedFlat,e] using fb)).elim
          simp [fa,fb,fz,eq]
        · exact (simple.elim fa fb).elim
      have tl : tight m g k t nxt := by
        intro n prog
        have incl : projectedStock m nxt ⊆ projectedStock m old := by
          rw [show nxt=insert z U from rfl,psIns]; exact Finset.insert_subset was ou
        have lo := low n (Grade.monotone incl le_rfl prog)
        change k+1≤n+(flatSet m old).card at lo
        omega
      obtain ⟨j,hj,v⟩ := ih tl
      change j+(flatSet m nxt).card=k at hj
      exact ⟨j,by change j+(flatSet m old).card=k+1; omega,same.symm ▸ v⟩
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      have same : (flatSet m old).card=(flatSet m U).card :=
        (countIns m a _ fa).trans (countIns m b _ fb)
      have new : z &&& m ∉ projectedStock m old := by
        intro was; have bad := loss was; omega
      have fz : ¬maskedFlat m z := by rintro (h|h) <;> apply new <;> simp [h,projectedStock]
      have cf : (flatSet m old).card=(flatSet m nxt).card := same.trans (countIns m z _ fz).symm
      have tl : tight m g k t nxt := by
        intro n prog
        have low' := low (n+1) (Or.inr (Or.inr ⟨_,oa,_,ob,d,Grade.monotone (by
          rw [show nxt=insert z U from rfl,psIns,zz]
          exact Finset.insert_subset_insert _ ou) le_rfl prog⟩))
        change k+1≤n+1+(flatSet m old).card at low'
        omega
      obtain ⟨j,hj,v⟩ := ih tl
      change j+(flatSet m nxt).card=k at hj
      refine ⟨j+1,by change j+1+(flatSet m old).card=k+1; omega,?_⟩
      simp only [viIns,fa,fb,ite_false]
      apply LiveWord.binary (d:=d) (by simpa [properWord,not_or,maskedFlat] using fa)
        (by simpa [properWord,not_or,maskedFlat] using fb)
      · intro ab
        apply new
        rw [zz,ab]
        simpa [binWord] using (show (if d then b &&& m else b &&& m) ∈ projectedStock m old by simpa)
      · intro mem; apply new; rw [zz,show old=insert a (insert b U) from rfl,psIns,psIns]
        exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (vsSub m U)) mem
      · simpa only [viIns,fz,ite_false,zz,z] using v
end TightProject

namespace Tensor511
open PackedRect
theorem orMember {xs : List Nat} {q : Nat} : (orL xs).testBit q = true ↔ ∃ a∈xs, a.testBit q = true := by
  induction xs with
  | nil => simp [orL]
  | cons a xs ih => simp [orL,ih]
def required (as : List Nat) := let t := tw as 0 0; as.map (priv t)
def clean (as : List Nat) (a : Nat) := a &&& ((orL (required as) ^^^ full) ||| priv (tw as 0 0) a)
def refresh (as : List Nat) := as.map (clean as)
theorem cleanSafe {zs : List ((Nat → Prop) × Nat)} (hp : Part zs) {z} (hz : z∈zs) {q} (hq : z.1 q) :
    (clean (zs.map Prod.snd) z.2).testBit q = true := by
  rw [clean,Nat.testBit_and,hp.sub _ hz _ hq,Bool.true_and,Nat.testBit_or,Nat.testBit_xor,full_tb,decide_eq_true (hp.bnd _ hz _ hq)]
  by_cases any : (orL (required (zs.map Prod.snd))).testBit q = true
  · obtain ⟨a,ha,hit⟩ := orMember.mp any
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    have uq := priv_in hp u hu q hit
    have same : u=z := by
      by_contra ne
      exact (pw_forall (fun a b h q p r => h q r p) zs hp.disj u hu z hz ne q uq hq)
    subst u
    simp [hit]
  · simp_all
theorem nextSafe {zs : List ((Nat → Prop) × Nat)} (hp : Part zs) :
    Part (zs.map (fun z => (z.1,clean (zs.map Prod.snd) z.2))) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z h; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h; exact hp.rect a ha
  · intro z h; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h; exact hp.bnd a ha
  · simpa only [List.pairwise_map] using hp.disj
  · intro q h; obtain ⟨a,ha,truth⟩ := hp.cov q h
    exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,truth⟩
  · intro z h; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h; exact fun q hq => cleanSafe hp ha hq
def possible : Nat → List Nat → Bool
  | 0,as => (full &&& orL as == full) && avOK1 as
  | t+1,as => possible t (refresh as)
theorem possibleSafe {zs : List ((Nat → Prop) × Nat)} (hp : Part zs) (t : Nat) :
    possible t (zs.map Prod.snd) = true := by
  induction t generalizing zs with
  | zero =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨beq_iff_eq.mpr (land_sub _ _ ?_),avOK1_sound hp⟩
    intro q hq
    rw [full_tb,decide_eq_true_eq] at hq
    obtain ⟨z,hz,yes⟩ := hp.cov q hq
    exact orMember.mpr ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,hp.sub z hz _ yes⟩
  | succ t ih =>
    simpa only [possible,refresh,List.map_map,Function.comp_def] using ih (nextSafe hp)
open PackedRect
abbrev Duo := Nat × Nat
def area (z : Duo) := z.1 ||| z.2
def atPol (s : Bool) (z : Duo) := if s then z.1 else z.2
structure Owner where
  take : Nat → Prop
  sgn : Bool
  masks : Duo
def Owner.view (x : Owner) := (x.take,area x.masks)
structure Divides (zs : List Owner) : Prop where
  part : Part (zs.map Owner.view)
  signed : ∀ z∈zs, ∀ q, z.take q → (atPol z.sgn z.masks).testBit q = true
def refineOne (t hsum : Nat) (x : Duo) : Duo :=
  let h := priv t (area x)
  let u := (hsum ^^^ full) ||| h
  (if h &&& x.1 = h then x.1 &&& u else 0, if h &&& x.2 = h then x.2 &&& u else 0)
def more (xs : List Duo) :=
  let as := xs.map area
  let t := tw as 0 0
  let hs := orL (as.map (priv t))
  xs.map (refineOne t hs)
def Owner.next (xs : List Duo) (x : Owner) :=
  let as := xs.map area
  let t := tw as 0 0
  let hs := orL (as.map (priv t))
  { x with masks := refineOne t hs x.masks }
theorem sigNext {zs : List Owner} (v : Divides zs) {z} (mem : z∈zs) {q} (yes : z.take q) :
    (atPol z.sgn (z.next (zs.map Owner.masks)).masks).testBit q = true := by
  let st := zs.map Owner.view
  let as := (zs.map Owner.masks).map area
  have eqs : st.map Prod.snd = as := by simp [as,st,Owner.view,List.map_map,Function.comp_def]
  have here : z.view∈st := List.mem_map.mpr ⟨z,mem,rfl⟩
  have hit (a : Nat) (h : (priv (tw as 0 0) (area z.masks)).testBit a = true) : z.take a := by
    apply priv_in v.part z.view here a
    simpa only [← eqs,st,Owner.view] using h
  have subset : priv (tw as 0 0) (area z.masks) &&& atPol z.sgn z.masks = priv (tw as 0 0) (area z.masks) :=
    land_sub _ _ (fun a h => v.signed _ mem a (hit a h))
  have can := cleanSafe v.part here yes
  change (clean (st.map Prod.snd) (area z.masks)).testBit q=true at can
  rw [eqs,clean,Nat.testBit_and,Bool.and_eq_true] at can
  have word := v.signed _ mem _ yes
  cases sg : z.sgn <;> simp only [sg,atPol,ite_true,Bool.false_eq_true,ite_false] at subset word ⊢
  all_goals dsimp [as] at subset; simp only [Owner.next,refineOne,subset,ite_true,Nat.testBit_and,word,Bool.true_and]; exact can.2
theorem nextDivides {zs : List Owner} (v : Divides zs) :
    Divides (zs.map (Owner.next (zs.map Owner.masks))) := by
  let xs := zs.map Owner.masks
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact v.part.rect u.view (List.mem_map.mpr ⟨u,hu,rfl⟩)
  · intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact v.part.bnd u.view (List.mem_map.mpr ⟨u,hu,rfl⟩)
  · simpa only [List.pairwise_map,Owner.view,Owner.next] using v.part.disj
  · intro q h; obtain ⟨x,hx,truth⟩ := v.part.cov q h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,rfl⟩,truth⟩
  · intro z hz q truth; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have sig := sigNext v hu truth
    change ((u.next _).masks.1 ||| (u.next _).masks.2).testBit q = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    cases sg : u.sgn <;> simp [sg,atPol] at sig
    · exact Or.inr sig
    · exact Or.inl sig
  · intro z hz q truth; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact sigNext v hu truth
def check : Nat → List Duo → Bool
  | 0,xs => possible 0 (xs.map area)
  | n+1,xs => check n (more xs)
theorem checkSound {zs : List Owner} (v : Divides zs) (n : Nat) : check n (zs.map Owner.masks) = true := by
  induction n generalizing zs with
  | zero => simpa only [check,List.map_map,Owner.view,Function.comp_def] using possibleSafe v.part 0
  | succ n ih =>
    simpa only [check,more,Owner.next,List.map_map,Function.comp_def] using ih (nextDivides v)
open CutFast
private theorem divChecker {ws : List Nat} (nd : ws.Nodup) (round : Nat) (chart : Nat → Duo) (pol : Nat → Bool)
    (label : Nat → Nat → Nat) (labelMem : ∀ p n, p<12 → n<12 → label p n ∈ ws.toFinset)
    (rectangle : ∀ p n q m, p<12 → n<12 → q<12 → m<12 →
      label p n = label q m → label p m = label p n)
    (available : ∀ p n, p<12 → n<12 → (atPol (pol (label p n)) (chart (label p n))).testBit (12*p+n) = true) :
    check round (ws.map chart) = true := by
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    area (chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b) % 12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ hp hn hp' hn' (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := labelMem (q/12) (q % 12) (by omega) (by omega)
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have bit := available (q/12) (q % 12) hp hn
      rw [same,Nat.div_add_mod] at bit
      change (area (chart w)).testBit q=true
      rw [area,Nat.testBit_or,Bool.or_eq_true]
      cases val : pol w <;> simp [atPol,val] at bit
      · exact Or.inr bit
      · exact Or.inl bit
  let owner (w : Nat) : Owner := ⟨(part w).1,pol w,chart w⟩
  have v : Divides (ws.map owner) := by
    refine ⟨?_,?_⟩
    · simpa only [List.map_map,Function.comp_def,owner,part,Owner.view] using partition
    · intro z mem q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
      obtain ⟨bound,eq⟩ := hq
      have bit := available (q/12) (q % 12) (by omega) (by omega)
      rwa [eq,Nat.div_add_mod] at bit
  simpa only [List.map_map,Function.comp_def,owner] using checkSound v round
def chart (t w : Nat) : Duo := ⟨dirPlane w,if t=0 then 0 else cPlane w &&& (rPlane w ^^^ PackedRect.full)⟩
def guard (round fuel t : Nat) (ws : List Nat) :=
  if ws.length+t=fuel+1 then check round (ws.map (chart t)) else true
theorem guardLive (round : Nat) {k t fuel : Nat} {ws : List Nat} (nd : ws.Nodup)
    (live : LiveWord (lcMask 156) (lcGoal 156) k t ws.toFinset) (cap : k≤fuel) : guard round fuel t ws=true := by
  unfold guard
  split
  next sz =>
    have hs := (liveWordSize live).2
    have sc : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    have tight : ws.toFinset.card+t=k+1 := by omega
    by_cases ht : t=0
    · subst t
      obtain ⟨f,m,r⟩ := kwFromLive live (by omega)
      let pp (p : Nat) (hp : p<12) : (lcGoal 156).testBit (12*p) = true := by rw [lcGoal_bit]; simp [show 12*p<156 by omega]
      let nn (n : Nat) : (lcGoal 156).testBit (156+n) = false := by rw [lcGoal_bit]; simp
      apply divChecker nd round (chart 0) (fun _ => true) (fun p n => f (12*p) (156+n))
      · exact fun p n hp _ => (m _ _ (pp p hp) (nn n)).1
      · exact fun p n q v hp hn hq hv => r _ _ _ _ (pp p hp) (pp q hq) (nn n) (nn v)
      · exact fun p n hp hn => dirPlaneBit _ p n hp hn (m _ _ (pp p hp) (nn n)).2.1 (m _ _ (pp p hp) (nn n)).2.2
    · obtain ⟨f,sg,m,rect⟩ := TightRect.signedKW live tight
      let pe (p : Nat) : TightRect.E (lcMask 156) (lcGoal 156) := ⟨12*(p % 12),by
        rw [lcMask_bit,lcGoal_bit]; exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩⟩
      let ne (n : Nat) : TightRect.N (lcMask 156) (lcGoal 156) := ⟨156+n % 12,by
        rw [lcMask_bit,lcGoal_bit]; exact ⟨decide_eq_true (by omega),decide_eq_false (by omega)⟩⟩
      apply divChecker nd round (chart t) sg (fun p n => f (pe p) (ne n))
      · exact fun p n _ _ => (m _ _).1
      · exact fun p n q v _ _ _ _ => rect _ _ _ _
      · intro p n hp hn
        let w := f (pe p) (ne n)
        have bp : w.testBit (12*p) = sg w := by simpa [pe,ne,w,Nat.mod_eq_of_lt hp] using (m (pe p) (ne n)).2.1
        have bn : w.testBit (156+n) = !sg w := by simpa [pe,ne,w,Nat.mod_eq_of_lt hn] using (m (pe p) (ne n)).2.2
        change (atPol (sg w) (chart t w)).testBit (12*p+n)=true
        cases sign : sg w
        · simp only [atPol,Bool.false_eq_true,ite_false,chart,ht,Nat.testBit_and,Nat.testBit_xor,cPlaneAt _ _ _ hp hn,rPlaneAt _ _ _ hp hn,bp,bn,sign,PackedRect.full_tb]
          simp [show 12*p+n<144 by omega]
        · exact dirPlaneBit _ _ _ hp hn (bp.trans sign) (by rw [bn,sign]; rfl)
  next => rfl
end Tensor511

namespace FourGuard
open Group507
set_option maxHeartbeats 0 in
theorem packed431 : Grade.Floor (lcMask 156) seqS431 (lcGoal 156) 10 1 := RawLookup.lower (d:=data) (fuel:=9) (ut:=1) (pins:=seqS431) LocalGuard.valid (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
def c431 : CheapGrade.Bound := ⟨lcMask 156,seqS431,10, (seqS431.flatMap (fun a => seqS431.flatMap (fun b => [a&&&b,a|||b]))).eraseDups⟩
set_option maxHeartbeats 0 in
theorem packed367 : Grade.Floor (lcMask 156) seqS367 (lcGoal 156) 10 1 := RawLookup.lower (d:=data) (fuel:=9) (ut:=1) (pins:=seqS367) LocalGuard.valid (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
def c367 : CheapGrade.Bound := ⟨lcMask 156,seqS367,10, (seqS367.flatMap (fun a => seqS367.flatMap (fun b => [a&&&b,a|||b]))).eraseDups⟩
set_option maxHeartbeats 0 in
theorem packed487 : Grade.Floor (lcMask 156) seqS487 (lcGoal 156) 10 1 := RawLookup.lower (d:=data) (fuel:=9) (ut:=1) (pins:=seqS487) LocalGuard.valid (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
def c487 : CheapGrade.Bound := ⟨lcMask 156,seqS487,10, (seqS487.flatMap (fun a => seqS487.flatMap (fun b => [a&&&b,a|||b]))).eraseDups⟩
def facts := [c431,c367,c487]
set_option maxHeartbeats 0 in
theorem ready : CheapGrade.Ready (lcMask 156) (lcGoal 156) 1 facts := by
  intro f mem
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨packed431,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨packed367,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨packed487,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
def good (k t : Nat) (ws : List Nat) := CheapGrade.allow 1 facts k t ws && LocalGuard.good k t ws && Tensor511.guard 3 k t ws
theorem admissible : WalkGuard.Admissible good := fun nd v le => Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨CheapGrade.allowed ready nd v le,LocalGuard.valid nd v le⟩,Tensor511.guardLive 3 nd v le⟩
end FourGuard

namespace JointFour
structure Face where
  mask : Nat
  inputs : List Nat
  cost : Nat
  extras : List Nat
  pos : List Nat
  neg : List Nat
  outside : Nat
  wires : List Nat
def Face.pairs (f : Face) := f.pos.length*f.neg.length
def Face.bound (f : Face) : CheapGrade.Bound :=
  ⟨LocalGrade.expand f.mask,f.inputs.map LocalGrade.expand,f.cost+1,f.extras.map LocalGrade.expand⟩
def Face.back (f : Face) (i : Fin 312) : Fin 312 := Fin.ofNat _ (if i.val<f.pairs then
  f.pos.getD (i.val/f.neg.length) f.outside else if i.val<2*f.pairs then
  f.neg.getD ((i.val-f.pairs)%f.neg.length) f.outside else f.outside)
def Face.valid (f : Face) : Bool := f.wires.all (fun w => w &&& lcMask f.pairs == w) && decide f.wires.Nodup &&
  decide (lcGoal f.pairs≠0 ∧ lcGoal f.pairs≠lcMask f.pairs) && (relabel f.back f.bound.mask == lcMask f.pairs) &&
  (relabel f.back ((lcGoal 156) &&& f.bound.mask) == lcGoal f.pairs) &&
  (f.bound.pins.map (relabel f.back) == f.wires) && (lcMask 156 &&& f.bound.mask == f.bound.mask) &&
  decide (¬maskedFlat f.bound.mask (lcGoal 156)) && f.bound.cheap.all (CheapGrade.available f.bound.pins)
def Face.loop (f : Face) (t : Nat) := treeBlock 0 (2^f.wires.length)
  (fun i => !lcUFast f.pairs f.cost t (rootWords f.wires i))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem faceReady (f : Face) (ok : f.valid=true) (loops : ∀ t≤1,f.loop t=true) :
    Grade.Floor f.bound.mask f.bound.pins ((lcGoal 156) &&& f.bound.mask) f.bound.lower 1 ∧
    lcMask 156 &&& f.bound.mask=f.bound.mask ∧ ¬maskedFlat f.bound.mask (lcGoal 156) ∧
      f.bound.cheap.all (CheapGrade.available f.bound.pins)=true := by
  simp only [Face.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm,nd⟩,pg⟩,mm⟩,gg⟩,pp⟩,sub⟩,proper⟩,cheap⟩ := ok
  refine ⟨?_,sub,proper,cheap⟩
  exact Grade.floorRelabel f.back (Grade.packedFloor (stockMaskedOfCheck hm) nd pg loops) mm gg pp
def d0 : Face := ⟨10568770,[0x810402,0x810040],3,[0x810000,0x810442],[12,72],[157,159],0,[163,172]⟩
def d1 : Face := ⟨2376449,[0x204100,0x40100],3,[256,0x244100],[0,96],[157,161],12,[92,172]⟩
def d2 : Face := ⟨2376449,[0x40201,0x40100],3,[0x40000,0x40301],[0,96],[157,161],12,[163,172]⟩
def d3 : Face := ⟨7402522,[0x102010,0x60c000,0x409018],3,[16,0x408000,0x70e010,0x50b018,0x60d018],[12,36,48],[156,157,158],0,[0x93c0,0x36c00,0x249f8]⟩
def d4 : Face := ⟨10568770,[0x204040,0x810040],3,[64,0xa14040],[12,72],[157,159],0,[92,172]⟩
def d5 : Face := ⟨7924501,[0x306201,0x408814,0x182010,0x60c100],5,[0x102000,0x204000,16,0x408000,0x70ea15,0x386211,0x58a814,0x70e301,0x60c914,0x78e110],[0,24,48,96],[156,157,158,162],12,[0x3333000f,0x44440ff0,0x99990f00,0x6666f000]⟩
def d6 : Face := ⟨29321187,[0x1830060,0x40221,0x810482,0x204140,0xc0180,0x11e2180],7,[32,0x810000,0x1020000,64,0x40000,0x1870261,128,0x18304e2,0x8506a3,256,0x1a34160,0x244361,0xa145c2,0xc03a1,0x8d0582,0x11e23a1,0x19f2582,0x2c41c0,0x13e61c0,0x18f01e0,0x19f21e0],[0,12,60,72,84,96],[156,157,159,160,161,162],24,[0x30c30c30c000fff000,0x41041041000003f03f,0x10410410403f000fc0,0x82082082fc0fc0000,0xc30c30c30fff000000,0xe79e79e79fff000000]⟩
def faces := [d0.bound,d1.bound,d2.bound,d3.bound,d4.bound,d5.bound,d6.bound]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem ready : CheapGrade.Ready (lcMask 156) (lcGoal 156) 1 faces := by
  intro f m
  simp only [faces,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply faceReady d0 (by decide +kernel)
    intro t ht
    interval_cases t
    all_goals change treeBlock 0 4 _=true
    all_goals iterate 2 (all_goals apply FreeWire.splitBlock)
    all_goals as_aux_lemma => decide +kernel
  · apply faceReady d1 (by decide +kernel)
    intro t ht
    interval_cases t
    all_goals change treeBlock 0 4 _=true
    all_goals iterate 2 (all_goals apply FreeWire.splitBlock)
    all_goals as_aux_lemma => decide +kernel
  · apply faceReady d2 (by decide +kernel)
    intro t ht
    interval_cases t
    all_goals change treeBlock 0 4 _=true
    all_goals iterate 2 (all_goals apply FreeWire.splitBlock)
    all_goals as_aux_lemma => decide +kernel
  · apply faceReady d3 (by decide +kernel)
    intro t ht
    interval_cases t
    all_goals change treeBlock 0 8 _=true
    all_goals iterate 3 (all_goals apply FreeWire.splitBlock)
    all_goals as_aux_lemma => decide +kernel
  · apply faceReady d4 (by decide +kernel)
    intro t ht
    interval_cases t
    all_goals change treeBlock 0 4 _=true
    all_goals iterate 2 (all_goals apply FreeWire.splitBlock)
    all_goals as_aux_lemma => decide +kernel
  · apply faceReady d5 (by decide +kernel)
    intro t ht
    interval_cases t
    all_goals change treeBlock 0 16 _=true
    all_goals iterate 4 (all_goals apply FreeWire.splitBlock)
    all_goals as_aux_lemma => decide +kernel
  · apply faceReady d6 (by decide +kernel)
    intro t ht
    interval_cases t
    all_goals change treeBlock 0 64 _=true
    all_goals iterate 6 (all_goals apply FreeWire.splitBlock)
    all_goals as_aux_lemma => decide +kernel
def good (k t : Nat) (ws : List Nat) := CheapGrade.allow 1 faces k t ws && FourGuard.good k t ws
theorem admissible : WalkGuard.Admissible good := fun nd v le =>
  Bool.and_eq_true_iff.mpr ⟨CheapGrade.allowed ready nd v le,FourGuard.admissible nd v le⟩
end JointFour

namespace WalkGuard
theorem close (good : Nat → Nat → List Nat → Bool) (valid : Admissible good)
    {bank place N fuel k t ws} (nodes : ∀ i<N, one good bank place N i=true)
    (nd : ws.Nodup) (closed : passes good bank place N fuel t ws=true) (le : k≤fuel) :
    ¬LiveWord (lcMask 156) (lcGoal 156) k t ws.toFinset := by
  intro live
  have yes := searchLive good valid (bank:=bank) (place:=place) (N:=N)
    (ceiling:=fuel+1) nd live le (fun p hp _ => sound good valid nodes _ _ hp rfl)
  simp [passes,yes] at closed
end WalkGuard

namespace GroupTerminal
def pins : List Nat := ([3171843,4233244,25362528,786816,264741,8459402,18489360,6340928] : List Nat).map RawLookup.word
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def data : RawLookup.Data := ⟨499,127,32,#[0x21765928c386140,0x5db28065a25965b,75564790415963032,0x70d79764030d4c6,0x6404c0000158788,0x5cb74f4c700938d,4786517751161173,0x51d0c00040c4015,0x28f75e55d040350,0x21e280540000080,0x4ce01538111c44f,0x2427dd09e24368d,0x58121c1974db6d5,0x65f6922c4551301,0x41600a4123cc610,0x547c16de191115,5167870333259974,0x35a54a7c03ca598,0x1d054028754e195,0x28031a70f71f4cb,0x7c231a54865274b,74381779371821002,0x3036873156116dd,0x6c549758d1995cd,0x4dc0d571d14075c,0x29f04075249b009,0x4c061e2c44cc644,0x19305a088455316,0x5590053c765e312,0x20a3804577d56df,0x69601170041d3c0,0x44e353242091045,0x4097005407cb61f,4899442303696896,0x4500000d0602057,5194118045705984,0x49529c752080200,0x45e1554010030ca,0x4851c009e0d848b,0x5df21d294241248,80235368854685441,0xe20101a68831b,0xc57571d715b600,4881836382991195,0x71101415240030d,0x4221514e38d7c5,0x2125122d4506651,0x24b21474560d080,0x50f5501d7106409,888427256051008],#[37,1,0,10,3,9,3,6,3,29,73,7,6,56,3,63,36,12,5,15,35,71,11,3,33,2,66,10,8,5,12,0,36,15,0,7,187,25,1,118,0,1,20,15,0,11,0,2,21,18,0,11,83,58,195,354,0,4,19,4,1,6,16,7,2,60,7,46,7,2,16,22,28,10,7,2,0,0,26,0,15,143,18,27,42,1,11,0,20,12,1,5,28,6,22,19,0,34,92,0,288,2,0,8,28,16,31,19,5,0,28,28,38,8,31,32,3,0,43,9,1,0,90,6,5,98,3],#[#[589464,147676695,23501621526,65286935,1089431,103108247,16328,147803927,172683462,439511,147672855,177313046,177411479,147511063,103483030,16280,0,210711,176829719,1390552,1523544,1171416,655256,698263,97112,23437795606,202206359,15208,1392088,96987927,147381015,86652695],#[946072,187356375,1390488,84190999,539543,276376,1054423,589528,168441111,111667991,22696252438,191995415,0,0,177321239,518759,0,111880855,111671831,880536,878247,0,183606551,1455511,111879831,7656,351960,177040535,1256151,937687,187161367,619992],#[1154968,0,173136087,0,65071895,0,176738406,0,73644695,128918166,128869271,0,0,12008,1538711,884440,1257368,1101719,111421079,425752,884376,1466328,19145561622,149559063,168360087,177329559,0,1179352,0,73706135,0,202206871],#[0,182708439,65057559,940759,56777110,323351,179647767,168651927,61336,47000,1289623,0,1154904,1301719,176747159,183117143,1138455,191995159,1466264,177038999,580199,176231831,176748695,782103,147738391,1275287,726743,73529879,1154840,183331991,67631895,111275543],#[523224,1472727,718744,176924055,1011608,588760,149478039,1373591,84341527,523032,176615831,173120279,572055,159963799,1238743,15064,471959,1318103,523160,185135254,1122183,177042583,185427094,171799,1389975,482967,588696,22659851286,177313111,97134359,176583959,928663],#[128656279,25409679510,73472663,1506968,65286871,84474391,7896,128591639,147805975,0,65317463,1420695,177313047,1358296,880279,1441176,16281,371094,1239511,1241048,160384919,177038743,73824791,437655,457624,727767,0,177313175,73675415,11752,588439,111764695],#[506647,488103,111816215,126936,1436071,520807,0,14824,187226775,176681367,1117991,147672599,306904,845527,137121175,31640,105376535,8104,1013656,1339031,187518615,23501556758,188028311,523096,16361,1326872,8088,147380759,120056599,1232727,176746903,176747671],#[15256,83945239,192011415,1052567,522839,111667863,1474008,830167,23501264918,16345,664935,1072600,814743,831384,14292132374,1441240,652071,183445654,13800,158451926,147741463,14056,863895,177485079,147790358,1382103,81883927,0,177296662,187161047,83915543,187876566],#[0,1506712,8152,491416,18918986262,18919278102,994967,718535,172683479,15080,183396759,276184,1055191,16088,515671,669528,111191703,191363351,65286743,120267671,817815,1202903,220951,490392,168652311,128804503,524056,518951,191509783,998039,668375,147380823],#[1390040,1169639,177153174,1381783,669464,65436183,128512663,1358744,0,192306327,183121175,111863447,0,425624,168360471,147527447,0,669656,1171160,669592,25678114966,128447255,815000,111667735,22622048406,1389976,877799,12200,490135,187125926,831448,126808],#[147528471,24067785878,8040,752407,0,668007,0,94892823,142724887,195351,0,0,0,187160919,488231,880280,0,524120,22696248342,0,149558871,260824,176583831,61092503,84170261,191720599,0,0,22696317206,183040151,0,588440],#[520999,1358279,22622531734,1465816,0,177315095,736152,0,0,147381783,0,187158630,765400,1187607,22695956502,176989591,12136,1463527,10794323988,831320,128510615,0,806551,391831,949144,1308887,65317655,819096,187483350,245656,97133911,1381735],#[912279,14248,0,111814295,177104279,176714134,735128,651687,1154887,186914007,130901655,651991,29486871,177313559,60928791,187128215,1482519,333014,172845719,149557350,176297303,1406359,1222294,1122200,111667799,105441943,845719,244311,1163032,1507224,580247,405143],#[1553815,177107351,307096,139096,76085783,588504,635799,111668759,1521239,177156246,1170135,1326488,176403863,1318487,185701654,185491862,120206103,806567,718552,112472,0,176682263,15320,0,73538135,18919342870,244375,73923095,138530582,790423,190125334,0],#[198522263,806311,653208,671576,880344,14184,183115990,160320407,182479255,1505943,124250903,130840,15272,7912,1154839,1435879,665383,1252055,1171352,149541030,84472471,671512,0,1325271,176738454,1038550,1522007,1435863,176746647,954006,176746711,1465559],#[177038487,155543,1253272,1209047,668455,73624,176681751,103271958,1437144,176289047,0,1392024,1432791,668439,668503,765848,0,896663,186883479]],128,256,#[0,513,1026,1056768,2113536,2052,4104,16,4227072,6340608,7398915,4233757,4234270,6346780,7405087,32,8454144,14794752,16908288,16908304,26426943,64,14802543,25363041,26419296,29595772,32767615,262144,265767,3436071,264757,4495933,7667263,8716288,25624672,25627237,29858429,128,8459915,11630219,12688542,15859359,25367690,25367786,8724143,12951231,524288,524304,20602896,20604435,22722588,26943504,25886816,26943600,31176828,789029,18751504,18754101,20868663,22985277,27208309,26948762,26948858,1851039,27213503,256,320,7397696,7399235,6340944,6347100,31703392,31709564,14800330,6610831,15065071,24830288,787842,1843584,3958659,5020060,8191903,789413,9240960,9246090,13475230,17695104,18751888,27211162,7127488,7133660,26149344,29321187,26151909,26154474,26157039,27206128],pins⟩
def places (i : Fin 312) : Fin 312 := Fin.ofNat _ (if i.val<156 then
    ([0,1,5,6,7,10,13,16,18] : List Nat).getD ((i.val/12) % 9) 0
  else ([2,3,8,11,12,15,17] : List Nat).getD ((i.val % 12) % 7) 0)
def nodes := RawLookup.check JointFour.good data
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b0 : treeBlock 0 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b42 : treeBlock 42 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b84 : treeBlock 84 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b126 : treeBlock 126 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b168 : treeBlock 168 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b210 : treeBlock 210 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b252 : treeBlock 252 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b294 : treeBlock 294 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b336 : treeBlock 336 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b378 : treeBlock 378 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b420 : treeBlock 420 42 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem b462 : treeBlock 462 37 nodes=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
theorem verified : treeBlock 0 499 nodes=true := (@treeBlock_merge 0 336 163 nodes (@treeBlock_merge 0 168 168 nodes (@treeBlock_merge 0 84 84 nodes (@treeBlock_merge 0 42 42 nodes b0 b42) (@treeBlock_merge 84 42 42 nodes b84 b126)) (@treeBlock_merge 168 84 84 nodes (@treeBlock_merge 168 42 42 nodes b168 b210) (@treeBlock_merge 252 42 42 nodes b252 b294))) (@treeBlock_merge 336 84 79 nodes (@treeBlock_merge 336 42 42 nodes b336 b378) (@treeBlock_merge 420 42 37 nodes b420 b462)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rawFloor : Grade.Floor 507375 [15,480,15360,491520,33825,67650,135300,270600] 337123 9 2 := by
  have f := RawLookup.lower (d:=data) (fuel:=8) (ut:=2) (pins:=pins) JointFour.admissible (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) verified (by intro t ht; interval_cases t <;> decide +kernel)
  exact Grade.floorRelabel places f (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem noNine {j : Nat} (cap : j≤9) : ¬LiveWord (lcMask 156) (lcGoal 156) j 1 pins.toFinset := by
  apply WalkGuard.close JointFour.good JointFour.admissible (bank:=RawLookup.state data) (place:=RawLookup.slot data) (N:=499) (fuel:=9)
    (fun a ha => treeBlock_at verified (i:=a) (Nat.zero_le _) ha) (by decide +kernel) (by decide +kernel) cap
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem noSeven {j : Nat} (cap : j≤9) : ¬LiveWord (lcMask 156) (lcGoal 156) j 1 (rootWords pins 254).toFinset := by
  apply WalkGuard.close JointFour.good JointFour.admissible (bank:=RawLookup.state data) (place:=RawLookup.slot data) (N:=499) (fuel:=9)
    (fun a ha => treeBlock_at verified (i:=a) (Nat.zero_le _) ha) (by decide +kernel) (by decide +kernel) cap
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem noNineTwo {j : Nat} (cap : j≤9) : ¬LiveWord (lcMask 156) (lcGoal 156) j 2 pins.toFinset := by
  apply WalkGuard.close JointFour.good JointFour.admissible (bank:=RawLookup.state data) (place:=RawLookup.slot data) (N:=499) (fuel:=9)
    (fun a ha => treeBlock_at verified (i:=a) (Nat.zero_le _) ha) (by decide +kernel) (by decide +kernel) cap
end GroupTerminal

namespace Joint507375w495p2
abbrev pins := GroupTerminal.pins
abbrev places := GroupTerminal.places
theorem rawFloor : Grade.Floor 507375 [15,480,15360,491520,33825,67650,135300,270600] 337123 9 2 := GroupTerminal.rawFloor
theorem noNine {j : Nat} (cap : j≤9) : ¬LiveWord (lcMask 156) (lcGoal 156) j 1 pins.toFinset := GroupTerminal.noNine cap
theorem noNineTwo {j : Nat} (cap : j≤9) : ¬LiveWord (lcMask 156) (lcGoal 156) j 2 pins.toFinset := GroupTerminal.noNineTwo cap
theorem noSeven {j : Nat} (cap : j≤9) : ¬LiveWord (lcMask 156) (lcGoal 156) j 1 (rootWords pins 254).toFinset := GroupTerminal.noSeven cap
end Joint507375w495p2

namespace TightProject
set_option maxHeartbeats 0 in
theorem injOn {m q d : Nat} (pick back : Fin d → Fin d) (qd : q ≤ d)
    (bounded : m < 2^q) (covers : ∀ i : Fin q, m.testBit i.val=true → (pick (back ⟨i.val,by omega⟩)).val=i.val)
    {a b : Nat} (ma : Masked m a) (mb : Masked m b) (eq : relabel pick a=relabel pick b) : a=b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : m.testBit i=true
  · have iq : i<q := by
      by_contra! bad
      have van := Nat.testBit_lt_two_pow (x:=m) (i:=i)
      have p : m < 2^i := lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide) bad)
      exact Bool.noConfusion (hi.symm.trans (van p))
    have h := congrArg (fun w : Nat => w.testBit (back ⟨i,by omega⟩).val) eq
    simp only [relabelBit,covers ⟨i,iq⟩ (by simpa using hi)] at h
    exact h
  · have off := Bool.eq_false_iff.mpr hi
    have van {w : Nat} (mw : Masked m w) : w.testBit i=false := by
      have v := congrArg (fun z : Nat => z.testBit i) mw
      simpa only [Nat.testBit_and,off,Bool.and_false] using v.symm
    exact (van ma).trans (van mb).symm
def inverse (i : Fin 312) : Fin 312 := Fin.ofNat _ (([0, 12, 156, 157, 0, 24, 36, 48, 158, 0, 60, 159, 160, 72, 0, 161, 84, 162, 96, 0, 0, 0, 0, 0, 0] : List Nat).getD i.val 0)
set_option maxHeartbeats 0 in
theorem impossible {k t i : Nat} (cap : k≤11) (grade : t≤2)
    (run : LiveWord 33554431 16065763 k t (rootWords full123883Raw i).toFinset)
    (flats : (flatSet 507375 (rootWords full123883Raw i).toFinset).card=2)
    (supply : projectedStock 507375 (rootWords full123883Raw i).toFinset ⊆
      insert 0 (insert 507375 ([15,480,15360,491520,33825,67650,135300,270600] : List Nat).toFinset))
    (bad : ∀ j≤9, ¬LiveWord (lcMask 156) (lcGoal 156) j t
      ((vis 507375 (rootWords full123883Raw i).toFinset).image (relabel Joint507375w495p2.places))) : False := by
  let m := 507375
  let src := (rootWords full123883Raw i).toFinset
  have lo : tight m 16065763 k t src := by
    intro n b
    rw [show (16065763 &&& m)=337123 by decide +kernel] at b
    have lim := Joint507375w495p2.rawFloor n t grade (Grade.monotone supply le_rfl b)
    change k≤n+(flatSet 507375 (rootWords full123883Raw i).toFinset).card
    omega
  obtain ⟨j,num,v⟩ := transfer run m (by decide +kernel) (by unfold maskedFlat; decide +kernel) lo
  have mapOk : ∀ x ∈ vis m src, Masked m x := by
    intro x h
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
    exact restrictWord _ _
  have inj := @injOn m 25 312 Joint507375w495p2.places inverse (by decide) (by decide +kernel) (by decide +kernel)
  have w := CutFast.liveReindex Joint507375w495p2.places (fun ha hb => inj ha hb) v mapOk
  have wm : relabel Joint507375w495p2.places m=lcMask 156 := by decide +kernel
  have wg : relabel Joint507375w495p2.places (16065763 &&& m)=lcGoal 156 := by decide +kernel
  rw [wm,wg] at w
  change j+(flatSet 507375 (rootWords full123883Raw i).toFinset).card=k at num
  exact bad j (by omega) w
set_option maxHeartbeats 0 in
theorem noFull {k : Nat} (cap : k≤11) (run : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 1023).toFinset) : False := by
  apply impossible cap (by decide) run (by decide +kernel) (by decide +kernel)
  rw [show (vis 507375 (rootWords full123883Raw 1023).toFinset).image (relabel Joint507375w495p2.places) =
    Joint507375w495p2.pins.toFinset by decide +kernel]
  exact fun j hj => Joint507375w495p2.noNine hj
set_option maxHeartbeats 0 in
theorem noRaw1022 {k : Nat} (cap : k≤11) (run : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw 1022).toFinset) : False := by
  apply impossible cap (by decide) run (by decide +kernel) (by decide +kernel)
  rw [show (vis 507375 (rootWords full123883Raw 1022).toFinset).image (relabel Joint507375w495p2.places) =
    (rootWords Joint507375w495p2.pins 254).toFinset by decide +kernel]
  exact fun j hj => Joint507375w495p2.noSeven hj
set_option maxHeartbeats 0 in
theorem noFullTwo {k : Nat} (cap : k≤11) (run : LiveWord 33554431 16065763 k 2 (rootWords full123883Raw 1023).toFinset) : False := by
  apply impossible cap (by decide) run (by decide +kernel) (by decide +kernel)
  rw [show (vis 507375 (rootWords full123883Raw 1023).toFinset).image (relabel Joint507375w495p2.places) =
    Joint507375w495p2.pins.toFinset by decide +kernel]
  exact fun j hj => Joint507375w495p2.noNineTwo hj
end TightProject

theorem oneCompact {i k : Nat}
    (x511 : ¬LiveWord (lcMask 156) (lcGoal 156) k 1 (rootWords full123883Bank 511).toFinset)
    (possible : i ∈ signedStocks) (cap : k≤11)
    (raw : LiveWord 33554431 16065763 k 1 (rootWords full123883Raw i).toFinset)
    (packed : LiveWord (lcMask 156) (lcGoal 156) k 1 (rootWords full123883Bank i).toFinset) : False := by
  by_cases quick : i ∈ gradeClosed
  · exact easyRaw quick cap raw
  have left : ∀ x ∈ signedStocks, x ∉ gradeClosed → x ∈ ([495, 511, 751, 766, 879, 895, 943, 959, 975, 991, 1007, 1015, 1019, 1022, 1023] : List Nat) := by decide +kernel
  have which := left i possible quick
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Minor33553439w493p4.closes495one cap raw
  · exact x511 packed
  · apply closeRawGrade (i:=751) gc14057901s171Raw _ _ _ _ cap raw <;> first | (unfold maskedFlat; decide +kernel) | decide +kernel
  · exact Minor32472030w734p6.closes766 cap raw
  · exact Minor16235535w365p10.closes879 cap raw
  · exact GP507375c9w431p5.closes895 cap raw
  · exact Minor16235535w429p10.closes943 cap raw
  · exact GP507375c9w431p5.closes959 cap raw
  · exact Minor16235535w429p10.closes943 cap (flipRaw (by decide +kernel) raw)
  · exact GP507375c9w431p5.closes959 cap (flipRaw (by decide +kernel) raw)
  · exact TP16236015c10w495p5.closes1007 cap raw
  · exact GP507375c9w431p5.closes1015 cap raw
  · exact GP507375c9w431p5.closes1015 cap (flipRaw (by decide +kernel) raw)
  · exact TightProject.noRaw1022 cap raw
  · exact TightProject.noFull cap raw

theorem full123883Joint
    (mono : ∀ {k S}, LiveWord 33554431 16065763 k 0 S → S ⊆ full123883Raw.toFinset → 12 ≤ k)
    (signed : ∀ t, 1 ≤ t → t ≤ 11 → ∀ i < 1024, ∀ k ≤ 11,
      LiveWord 33554431 16065763 k t (rootWords full123883Raw i).toFinset →
      ¬LiveWord (lcMask 156) (lcGoal 156) k t (rootWords full123883Bank i).toFinset) :
    Lower 33554431 full123883Raw 16065763 12 := by
  have masked : ∀ w ∈ full123883Raw, Masked 33554431 w := stockMaskedOfCheck (by decide +kernel)
  apply CutFast.rawBoundTokens (fuel := 11) masked (by unfold properWord; decide +kernel) (by decide +kernel)
  intro t i ht hi k hk live
  have sub : (rootWords full123883Raw i).toFinset ⊆ full123883Raw.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr ((rootWordSublist _ _).subset (List.mem_toFinset.mp hw))
  by_cases hzero : t = 0
  · subst t
    have h := mono live sub
    omega
  · have transferred := CutFast.liveReindex full123883ToPack
      (mask := fullMask 25) (CutFast.reindexInj full123883ToPack full123883ToRaw
        (q := 25) (by decide) (by decide +kernel)) live (fun w hw => masked w (List.mem_toFinset.mp (sub hw)))
    have maskEq : relabel full123883ToPack (fullMask 25) = lcMask 156 := by decide +kernel
    have goalEq : relabel full123883ToPack 16065763 = lcGoal 156 := by decide +kernel
    have bankEq : full123883Raw.map (relabel full123883ToPack) = full123883Bank := by decide +kernel
    rw [maskEq,goalEq,← CutFast.rootMap,bankEq] at transferred
    exact signed t (by omega) ht i hi k hk live transferred

namespace MonoOrbit
def saltPacked0 : Array Nat := #[0x1c8341c40707806,0x130e60640f14c00,0x6c8d06c020101f,0x380d00c0002801,0x4000002f00003,0x5401200ec0000d,0x30003c06900067,0x480002c1f02403,0x64000040e4ac,0x4150042800036,0x580f00c1900c07,0x28030100700807,0x644508c01,0x4010000b403,0x18011340c04800,0x14030700b01c1c,0x30100701024,0x148000000b017,0x94151ac8600003,0x2813084af4140b,0x2057f0001b06400,0x2f0040a43100433,0x24060400906425,0x120000240302439,0xb4200281830400,0xc0b0400100017,0x4405000c004c01,0x1c00050050d023,0xf0001500a2245f,0x54020d80348c0a,0x6405000050013e,0x47000000d450,0x30020080102402,0x14120000b02c07,0x34060000c00005,0x1900c6f05002,0x18334f40001416,0x4d8010001118c08,0x4090bc6431c1e,0x4030000c23400,0x34b40240c08402,0x4a0000340a0001f,0x8000081e03401,0x3c0f01c250100a,0x980c0000b12837,0x4020940a00035,0xc8f0102b008ac,0x260022040000048,0x84d9080100c03,0xc38094351b8c3,0x10052280f2200b,0x64091527f00c1c,0x1340a078650088e,0x150642f10001,0x432240c02004,0x6d5b0000100003,0x2c1310c1015405,0x50094f4dd15003,0x15831014041c42f,0x3cc30000307801,0x4c000080409030,0x210081101016,0xf4050001101410,0xd516c0700034]
def saltPacked1 : Array Nat := #[0x134180917809,0x300f005560000a,0x38000840603804,0xc0500c0000011,0x4281b0081d00000,0x1c570f80501805,0xb90100700016,0xd9090182305400,0x74360001402c04,0x130161ac0800c08,0x17901c000e000,0x1810014b70002e,0x34011d84c13c00,26]
def saltPacked (i : Nat) : Nat := (if i<64 then saltPacked0 else saltPacked1)[i % 64]?.getD 0
def salt (i : Nat) : Nat := (saltPacked (i/6) >>> (10*(i % 6))) &&& 1023
def rawTokenPacked0 : Array Nat := #[0x5255d5329b3631,0x1c52059c629bae,0x2761039d001a5e,0x51f8895af93458,0x140e65122b55f9,0x3d38d706ae865e,0x29c4537115a52b,0x24413cc0182d64,0x284b6ccb2351c9,0x35fcf5764f4938,0x50ae7d786751cf,0xa34cd758bf9e0,0x265520771d2ea6,0x2ebf9c3991c64,0x1bbb82808ce14a,0x5ee942d4ec30ad,0x36a274fb080131,0x65f2bf9d71f9d8,0x3b02cfa2da56f6,0x334da0545e59ad,0x5477a262817ede,0x6c977462ecd4e8,0x645bf15e683436,0x62be78451ca526,0x67bae6bfa891e6,0x11d337a3541413,0x659e94b89f6a2e,0x72c4db27291064,0x402654f34ccb77,0x3d49db7490f33a,0x38ec255a67b979,0x463d3f56edeefe,0x3100bb096e0534,0x65a1ff11f8b520,0x6f2b8f556374c7,0x4f55a24137d542,0x1135340a26c1e8,0x24a3a2198d107b,0x42d62d2d94f8bc,0xfc124f64458e9,0x33daec4a2fb016,0x54bb1e4641d901,0x14c8386689dc01,0x429706a79561eb,0x670d60cd915995,0x4f2220ae8a3087,0x1b06ca7f869022,0x1afe104f84b362,0x6a2e6d548e58e4,0x49780e691ae9ef,0x3c479985c1b2bc,0x3fd2a41bef3492,0x31e786c6cfc1fc,0x7026861d5b911,0x39d76b90ab3692,0x2f3c1447f293dc,0x22c801c51f708f,0x5f37f29d1b3dfa,0x7057556440223c,0x175c6c2c87f473,0x43543e19c545cd,0x4cd9a90c44badf,0x3690ae0d55fae8,0x7305febd9cc95b]
def rawTokenPacked1 : Array Nat := #[0xdb9b483c23895,0x5bc06464d68380,0x10b3220a5acb13,0x17e9165ad90838,0x5434b0a2cbd1bc,0x44b7f634c31960,0x269814a4c1099f,0x55a9557c42d90a,0x37a7ecd15d40f2,0x420cfad3186be9,0x2c9ac313b02391,0x4088a8b357ee1b,0x5cea794b68b66d,0x20ad1eb70129c0,0x42babfaa09755d,0x16ec00ef60cbc7,0xddac475f3c204,0x2b0bbcf9463306,0x5e5a1f932ca45e,0x15bbed2d116ad,0x67e64e03ebd000,0x515b94aa5692c0,0x249caa4f50d2af,0xdb915675ecf,0xa8865d00000,0x59669fd408d350,0x3d831a339bb2f0,0x710d0251d95,0x6a500163b17a81,0x446afe6b8003f7,0x2880018ca5a800,0x8e692fd4cf443,0x22a6409c2510ef,0x6137e0151efe46,0x1a98a9fa182,0x585441a036c1b6,0x55c1dc5534f56c,0x3e1b311e81e42a,0x6ae4aaf42a607d,0x6600131db0b373,0x18f7d195d5d86c,0x9859cf6a880a2,0x2799a37cb48498,0x4678993f227a72,0xc05bc97713e24,0x5a4d488b50746f,0x35426470aa46d3,0x39cc728c07aa95,0x90a70585bcc7c,0x58c81fc6486ddb,0x143c811e5d310c,0x35c5d9806fabbe,0x3d2ab399a1f2c3,0x43d30929d7d26b,0xd7054c271132b,0x7423f73c1e73d6,0x301bc974d985a9,0x5564cf3f78fd49,0x68a2c854f2b302,0xcce6bc8c26518,0x2f49e9a60124ec,0x5391e0042252e5,0x21890cd0d85b08,0xd07bc615e4c34]
def rawTokenPacked2 : Array Nat := #[0x60ce38e300c339,0x33139c8a03c8b3,0x221256d78d5729,0x676618b290e570,0x684c0726c1f504,0x6cca5c2bf605d1,0x426dac74a568f8,0x3db72eff996e6a,0x40dba9430a7d3f,0x462649ba9a3756,0x2b5bdb25087e7c,0x2a63302e0395ef,0x4a0961561fd378,0x39e69adf6c0385,0x6b30d34715b651,0x44d9f53bf1a942,0x4520d64c09cb93,0x109b5e6b1bfc0e,0xcf04c77ad61a0,0x1b462ff2a2dd,0x4e80b7fd0b9f6,0x614350b4cd5ef5,0x6020145a42c0d9,0x66c24118735e96,0x609712386f02a0,0x58814c01878ba7,0x39ab21c68659d0,0x1498e29a04cde9,0x5824662e61133e,0x5b02bd5b50a173,0x6284f046c1829d,0x3686b6edb8334e,0x689785c0abe1ec,0x3172394a7634f6,0x2f2258b2143cf3,0x5d7da87d4b84e0,0x36c63f6e0ae07e,0x440513b90ca528,0x17b168a654a137,0x42f5725a11d6db,0xbee0096b403,0xf7cb63ae0fbea,0x203a00b06410ae,0x53798400343535,0x6b448c9bc13ba2,0x1a74988222e30a,0x2b37089ee366b8,0x4f90d5425974d7,0x45662a5f40018c,0x14157d69a89b8b,0xd599dd1de7b07,0x1745da1680023f,0x52c8ca2e800210,0x17b22818e,0x3e700000278800,0x445891fd0dcfe,0x30300af5c00000,0x35a1a2000f2000,0x2d5a806e2cea05,0x48c6e8000c0158,0x5ce2918cb51,0xb6a82fae24e5c,0xa305aa52,0x4bc136000612f1]
def rawTokenPacked3 : Array Nat := #[0x3f81c5146572b8,0x7f8c893562d,0x3c8190ecdf9cc8,0x648b86fbc52f5c,0x19d7ab93a54430,0x314154e8d7c6f9,0x5034ac0003e1a3,0x46dd07a73a0860,0x60fc0ad09a2332,0x4a430ce3ccb49e,0x6064e37adbae15,0x176df8002d9382,0x6c5d193e155178,0x3b4a60ded945da,0x6182ac2ded045b,0x1ece6b16eaa96,0x3bc20f8fad5000,0x3adadfa74285bf,0x26ce41722dd398,0x61e66a27234eb9,0xda4026231ee4b,0x2c672a6271e4e7,0x6797c4bb9cf992,0x3525010ce82ed7,0x1eabd11c0b6cfb,0x5e7a239c903125,0x30f0f0e1eb720d,0x2e634222139ee0,0x61044ee592e381,0x2bd2c59bcb659e,0x63027f0b32c17c,0x2ef41685810563,0x2f73b6c69a38cd,0x1c86799975b27d,0x8a9cda38e6d93,0x848d0a606b0a1,0x599acbaf128906,0x6c29d217c893a0,0x5c243ad8dc86a0,0x5512311c8750dc,0x371ae9a561961c,0x2f566778b34428,0x356b763ed21b7e,0x1e3d6b4aa17122,0x633b7d2c94dcc4,0x6cad747524fbf2,0x2d9e715198e2c2,0x1f26dd1d392082,0xdecd223602000,0x567a8b8d07b410,0x5f025fadd63e41,0xd83ceb91c35fd,0x4202408f33b6b,0x103e54acb31488,0x31118bb56ec12d,0xb1a9c732a563a,0x3921faf04c800c,0x115056b528a66e,0x74d2d40000065d,0x3a1515c0570568,0x5dd000b8400508,0x27e78a89058181,0x6c01780027f,0x621b6a5df719c6]
def rawTokenPacked4 : Array Nat := #[0xec3bb0dc733ca,0x3bf2abb497db2f,0x2fca74000001ca,0x10e00165c0027c,0x7a51a23137592,0x15d4ea1054bb1d,0x2e9306d90ff917,0x5ea1f49de0a108,0x5fe000d0527000,0x7fe00016c06,0x3610000000005c,0x2647e28249369b,0x3dd1f276afa0ed,0x2f914e07e9b507,0x2eb369a85ddbb8,0x37ccee00109b04,0x39b28958189240,0x6a776ec38e9800,0x3be0009e51b,0xf467ef9a1d72f,0x748abce34d9853,0x97058005e3,0x2da0008d2fda19,0x4807c9d388b4c1,0xf3135771d24be,0x207de18b21c466,0x744e76542776bf,0x2e37c0e29dcbc6,0x2c0907c18c068,0x48588aa3a99b72,0x4119a46fdf1ea3,0x20cb178b9a4412,0x6aa4f447a13bc0,0x2dc905]
def rawTokenPacked (i : Nat) : Nat := (if i<128 then (if i<64 then rawTokenPacked0 else rawTokenPacked1) else (if i<192 then rawTokenPacked2 else (if i<256 then rawTokenPacked3 else rawTokenPacked4)))[i % 64]?.getD 0
def rawToken (i : Nat) : Nat := (rawTokenPacked (i/5) >>> (11*(i % 5))) &&& 2047
def reprCode0 : Array Nat := #[0x1aa5203,0x1867a03,0xd59e7a03,0x16a7a33,0xb53e4333,0xd3290054,0xcf2d0054,0xded57054,0xcad59854,0x6fced59854,0xb4f99854,0x5a9d1d9854,0xb53d0074,0xb4d598f4,0xdee54184,0xded54194,0xd6e541b4,0xdd0d41b4,0xb4e541e4,0xb4e54204,0xb6e54204,0xc2e54204,0x6acee54204,0xb4ed4204,0xb4fd4204,0xb50d4204,0x5a9b154204,0x5a9f154204,0x5a9f214204,0x6ab5214204,0x5a72a10015,0x5a6aa10025,0x5a72a10035,0x5a72a10045,0x6992804855,0x6f84984855,0x698c984855,0x2d4c8ec84855,0x5a6acc7055,0x6f6aa0c055,0x6f6a98d055,0x6b6aa0d855,0x6980a0d855,0x6882a0d855,0x6e84a0d855,0x5a82acd855,0x6e6ab8d855,0x5a6aa0f055,0x6968a10055,0x5a6aa10055,0x5b6aa10055,0x5d6aa10055,0x5f6aa10055,0x606aa10055,0x656aa10055,0x37e76aa10055,0x5a6ca10055,0x5a70a10055,0x5a74a10055,0x5a7ca10055,0x5a84a10055,0x2d4e8ea10055,0x5a6aa50055,0x5a6aad0055]
def reprCode1 : Array Nat := #[0x5a6ab90055,0x2d4e6ac10055,0x2d4e6acd0055,0x33da6acd0055,0x5a94d50055,0x5a6aa10065,0x5a72a10075,0x5a6aa10085,0x5a72a100d5,0x5a6aa100f5,0x6e72a0d985,0x5a72a10185,0x6e6aa0d995,0x5a6aa10195,0x5a72a0f9b5,0x2d4d72a101b5,0x2d4f72a101b5,0x6fc4e531b5,0x375a9ee541b5,0x5aa8e541b5,0x6fb4e541b5,0x6ebce541b5,0x6ecce541b5,0x6ecee541b5,0x6ed8e541b5,0x5a72a101c5,0x5a72a11205,0x5a72bd4205,0x5a72c14205,0x5a72cd4205,0x5aa0e54205,0x5aa4e54205,0x5aace54205,0x5aaee54205,0x5eb4e54205,0x63b4e54205,0x67b4e54205,0x6cb4e54205,0x2d3550802816,0x2d394c804816,0x2d39506c9016,0x2d3550709016,0x2d354c804826,0x2d3550802836,0x2d394c804836,0x2d3550802846,0x2d394c804846,0x34c936484856,0x16a6445e484856,0x37b54c604856,0x35b54c6c4856,0x34c04c6c4856,0x34414c6c4856,0x37424c6c4856,0x2d41546c4856,0x2d354c784856,0x33354a804856,0x2d354c804856,0x2db54c804856,0x2e354c804856,0x2eb54c804856,0x32354c804856,0x2d364c804856,0x2d374c804856]
def reprCode2 : Array Nat := #[0x2d384c804856,0x2d3a4c804856,0x2d3d4c804856,0x2d424c804856,0x16a6474c804856,0x2d4b4c804856,0x2d3950804856,0x2d354c844856,0x2d3562984856,0x16a3b564984856,0x2d354c805056,0x2d354c805856,0x2d354c806056,0x2d3550806856,0x2d3550807056,0x2d354c808056,0x2d414c6c8856,0x2d354c808856,0x2d355080b856,0x3735506cc056,0x2d355080c056,0x37354c6cd056,0x2d354c80d056,0x2d35507cd856,0x16a7355080d856,0x2d395080d856,0x37e26a98d856,0x38626a98d856,0x386d6a98d856,0x37627298d856,0x2d406aa0d856,0x2d546aa0d856,0x37da6aa0d856,0x375e6aa0d856,0x37626aa0d856,0x37666aa0d856,0x37676aa0d856,0x37696aa0d856,0x376c6aa0d856,0x375a72a0d856,0x2d355080e056,0x2d355080e856,0x2d3550890056,0x2d3550910056,0x2d355ea10056,0x2d3560a10056,0x2d3566a10056,0x2d3568a10056,0x2d396aa10056,0x2d3c6aa10056,0x2d446aa10056,0x2d476aa10056,0x2d506aa10056,0x2d526aa10056,0x2d536aa10056,0x2d566aa10056,0x2d576aa10056,0x2d596aa10056,0x2f5a6aa10056,0x315a6aa10056,0x31da6aa10056,0x33da6aa10056,0x34da6aa10056,0x365a6aa10056]
def reprCode3 : Array Nat := #[0x2d5172a10056,0x5a72a10056,0x169cb5509901b6,0x2d39509901b6,0x315e6a9901b6,0x315a729901b6,0x2d5172a101b6,0x5a72a101b6,0x3762a4d531b6,0x3762bcd531b6,0x3762a2e531b6,0x3762b4e531b6,0x6ec4e531b6,0x375aa2e541b6,0x6eb4e541b6,0x5aa2e54206,0xb4e54206,0x169aa640242817,0x169aa836482817,0x169ca636484817,0x169aa638484817,0x169aa636484827,0x169aa640242837,0x169ca636484837,0x169aa640242847,0x169ca636484847,0x169aa640344857,0x18daa630484857,0x16daa636484857,0x175aa636484857,0x169b2636484857,0x169c2636484857,0x169d2636484857,0x16a12636484857,0xb53222636484857,0x169ca836484857,0x169aa6364c4857,0x169aa636504857,0x169aa636544857,0x169aa640584857,0x1b9aa636604857,0x169aa640604857,0x169aa63e6c4857,0xb531aa6406c4857,0x1b1aa6406c4857,0x169ca6406c4857,0x169aac4c6c4857,0x16aa354c6c4857,0x1b2ab54c6c4857,0x16abb54c6c4857,0x1bed354c6c4857,0x1c2d354c6c4857,0x1baf354c6c4857,0x1bb3354c6c4857,0x1bb6354c6c4857,0x1c36354c6c4857,0x1bad394c6c4857,0x169aa640704857,0x169aa644804857,0x169aa64a804857,0x169aa74c804857,0x169aa84c804857,0x169aad4c804857,0x169aaf4c804857]
def reprCode4 : Array Nat := #[0x169ab24c804857,0x16a6354c804857,0x16a8354c804857,0x16a9354c804857,0x16aab54c804857,0x16ab354c804857,0x16abb54c804857,0x16ac354c804857,0x17ad354c804857,0x18ed354c804857,0x19ad354c804857,0x1b2d354c804857,0x1bad354c804857,0x1bed354c804857,0x16a8b94c804857,0x2d394c804857,0x169aa84c80d857,0x16a9b54c80d857,0x18ad354c80d857,0x16a8b55080d857,0x2d355080d857,0x1bb1516a98d857,0x16aad36a98d857,0x1bad536a98d857,0x1bb15a6a98d857,0x37626a98d857,0x1bad516aa0d857,0x375a6aa0d857,0x2d516aa10057,0x5a6aa10057,0xb4d531b24242818,0xb4d531b24242838,0xb4d531b24242848,0xb4d531b24344858,0xb4d531b30484858,0xb4d531c36484858,0xb4d532036484858,0xb4d57a636484858,0xb541aa636484858,0xd945aa636484858,0xb549aa636484858,0xb559aa636484858,0xbd69aa636484858,0xc769aa636484858,0xd969aa636484858,0x1b1aa636484858,0xb545ca636484858,0x169ca636484858,0xb545aa6406c4858,0x169aa6406c4858,0xb5568b54c6c4858,0xdd6a8b54c6c4858,0x16aab54c6c4858,0x1bad354c6c4858,0x16a8b54c804858,0x2d354c804858,0xb545aa636484859,0x169aa636484859]
def reprCode (i : Nat) : Nat := (if i<128 then (if i<64 then reprCode0 else reprCode1) else (if i<192 then reprCode2 else (if i<256 then reprCode3 else reprCode4)))[i % 64]?.getD 0
def wordsPacked0 : Array Nat := #[0x300010000,0xf00080004,0x4f0042001f,0xf200f100f0,0x21000ff00f8,0x4f002f0021f,0xf020f010f00,0xff00f0f0f08,0x10f0100f1000,0x11f1111f1111,0x1f111f001711,0x1f531f1f1f13,0x222220001ff1,0x22f322f2222f,0x2f0026f22622,0x333332f22f22,0x3f333f1133f3,0x444440003ff3,0x444c44464445,0x445f4454444f,0x4654464444f4,0x4f444f00465f,0x5555544f5444,0x5f555f11555f,0x62f262225f5f,0x666f66666444,0x800066ff66f6,0x88f8888f8888,0x99998f888f00,0xccccaaaa9f99,0xf002f001f000,0xf010f00ff008,0xf0f0f042f040,0xf210f200f111,0xf400f2f2f222,0xf600f44ff444,0xff00f8f8f888,0xff88ff11,0x400030002,0x20f000f0008,0xf00040f0401,0xf080f010f02,0x21f02100f0f,0xf00f400f10,0xf800f100f2,0x20000ff000ff,0x22222f00200f,0x22722f22222f,0x22f322f220f0,0x2ff226f322ff,0x111f11111000,0x11511f131f11,0x11f110f01f51,0x3f3333333f11,0x3ff333f332f2,0x444644444000,0x444f444c4445,0x4f44464f4644,0x465f46544454,0x644444f440f0,0x666f6666644f,0x66ff66f662f2,0x54445f115111,0x5f55555f5555]
def wordsPacked1 : Array Nat := #[0x888880005f5f,0x80f08f88888f,0xaafaaaaa88f8,0xf000cccc9999,0xf008f001f002,0xf400f200f00f,0xf222ff00f401,0xf111f210f010,0xf444f040ff11,0xf888f050f44f,0xf2f2f0f0ff88,0x100000f8f8,0x8000200050,0x4200f100f0,0x1f000f00f2,0xff008f004f,0x40f04f10401,0xf100f00020f,0xff00f800f40,0x10f010000f0f,0x11f11111100f,0x1f001711111f,0x1ff11f511f11,0x40001f1f1f53,0x444f44f44444,0x464f4644445f,0x544f4f444f00,0x5f11555f5555,0x20005f5f5f55,0x226222322222,0x222322f222a2,0x2622222f22f3,0x2f0026f32623,0x32f232222f22,0x3f1133f33333,0x64443ff33f33,0x66666222644f,0x66ff666f66f6,0x88f888888000,0x8f888f00888f,0xcccc9f999999,0xf010f000aaaa,0xf0f0f080f040,0xf042f002f001,0xf400f111f00f,0xf44ff444f401,0xf2f2f222f200,0xf88ff888f600,0xff88ff11ff00,0x60002000000,0xf0008000100,0xf0104010f02,0x40f020f000f,0x420f0f080f,0x1f004f0f42,0x4f002f000f0,0xff0ff008f0,0x200f2f002000,0x222f2f222222,0x22f220f02272,0x26f32ff226f2,0x4444400022ff,0x464f444f4f44,0x40f0445f4454]
def wordsPacked2 : Array Nat := #[0x6666644f44f4,0x66f662f2666f,0x1111100066ff,0x191115111311,0x1f1311131f11,0x11531151111f,0x11f110f01f53,0x33333f113111,0x33f332f23f33,0x544f54443ff3,0x5f5555555111,0x80005f5f555f,0x888f8f888888,0xaaaa88f880f0,0x9999ccccaafa,0xf400f200f000,0xf002ff00f800,0xf00ff401f001,0xf042f040f222,0xf010f44ff444,0xf050ff11f111,0xf0f0f88ff888,0xf8f8f2f2,0x2000500040,0x4f000f00080,0xf0002f00210,0xf800f100f40,0x4f104010ff0,0xf0f020f01,0x8f001f004f,0x40000f0f00ff,0x44444f0040f0,0x44474f4444f4,0x445f444f400f,0x4f4f465f44ff,0x11f111111000,0x11131f511f11,0x111f100f1f13,0x5f5555555f11,0x5f5f555f544f,0x226222222000,0x22f222a22232,0x2f2226f22622,0x26f326232223,0x6222222f200f,0x66f6666662f2,0x66ff666f644f,0x32223f113111,0x3f3333f33333,0x888880003ff3,0x800f8f8888f8,0xcccfcccc888f,0xf000aaaa9999,0xf080f010f040,0xf200f400f0f0,0xf444ff00f210,0xf111f401f001,0xf222f002ff11,0xf888f003f2f2,0xf44ff00fff88,0x4000000f88f,0x80001000600,0x2100f400f00,0x4f000f00f10]
def wordsPacked3 : Array Nat := #[0xff008f002f0,0xf20f420042,0x40f000f00f1,0xf0f080f020f,0x4f00400000ff,0x4f44444440f0,0x400f444744f4,0x4f4f464f444f,0x200044ff465f,0x22f22f222222,0x22f3222326f2,0x62f2222f200f,0x644f66f66666,0x100066ff666f,0x131115111111,0x11511f111911,0x111311f11f51,0x100f1f531153,0x5f115111111f,0x544f5f555555,0x32225f5f555f,0x3333311132f2,0x3ff333f33f33,0x8f8888888000,0x888f800f88f8,0xaaaacccfcccc,0xf400f0009999,0xff00f800f200,0xf210f010f040,0xf002f444f0f0,0xf2f2f222f042,0xff11f111f001,0xf8f8f888f003,0xf88ff44ff00f]
def wordsPacked (i : Nat) : Nat := (if i<128 then (if i<64 then wordsPacked0 else wordsPacked1) else (if i<192 then wordsPacked2 else wordsPacked3))[i % 64]?.getD 0
def words (i : Nat) : Nat := (wordsPacked (i/3) >>> (16*(i % 3))) &&& 65535
def lookupCode (h : Nat) := rawToken (((h/463)+salt (h % 463)) % 1447)
def decode : Nat → Nat → List Nat
  | 0,_ => []
  | j+1,w => if w=0 then [] else w % 128 :: decode j (w/128)
def codes (i : Nat) := decode 10 (reprCode i/16)
def budget (i : Nat) := reprCode i % 16
def wordAt (p i : Nat) := if i<113 then words (p*113+i) else 0
def stock (i p : Nat) := (codes i).map (wordAt p)
def permList (p : Fin 6) : List Nat := ([[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[1,0,2,3,9,8,10,11,5,4,6,7,13,12,14,15],[4,6,5,7,0,2,1,3,8,10,9,11,12,14,13,15],[6,4,5,7,10,8,9,11,2,0,1,3,14,12,13,15],[9,10,8,11,1,2,0,3,5,6,4,7,13,14,12,15],[10,9,8,11,6,5,4,7,2,1,0,3,14,13,12,15]] : List (List Nat)).getD p.val []
def select (p : Fin 6) (i : Fin 16) : Fin 16 := Fin.ofNat _ ((permList p).getD i.val 0)
def inverse (p : Fin 6) : Fin 6 := Fin.ofNat _ (([0,1,2,4,3,5] : List Nat).getD p.val 0)
def N : Nat := 314
def goal : Nat := 30291
def roots : List Nat := [15,240,3840,61440,4369,8738,17476,34952]
def chart : {r : List Nat // r.length=24} := ⟨[0,1,4,6,9,10,12,13,14,0,1,4,2,3,5,7,8,11,15,2,3,5,7,8],rfl⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wm (p : Fin 6) (c : Nat) : Masked (fullMask 16) (wordAt p.val c) := by
  by_cases hc : c<113
  · exact (show ∀ u : Fin 6, ∀ v : Fin 113, Masked (fullMask 16) (wordAt u.val v.val) by unfold Masked; decide +kernel) p ⟨c,hc⟩
  · simp [wordAt,hc,Masked]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem wordRound (p : Fin 6) (c : Nat) :
    relabel (select (inverse p)) (wordAt p.val c) = wordAt 0 c := by
  by_cases hc : c<113
  · exact (show ∀ u : Fin 6, ∀ v : Fin 113, relabel (select (inverse u)) (wordAt u.val v.val)=wordAt 0 v.val by decide +kernel) p ⟨c,hc⟩
  · simp [wordAt,hc,relabelZero]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fromAlias {i k : Nat} (p : Fin 6)
    (live : LiveWord 65535 goal k 0 (stock i p.val).toFinset) :
    LiveWord 65535 goal k 0 (stock i 0).toFinset := by
  have inv : ∀ (u : Fin 6) (x : Fin 16), (select (inverse u) (select u x)).val=x.val := by decide +kernel
  have h := CutFast.liveReindex (select (inverse p)) (mask:=fullMask 16)
    (CutFast.reindexInj (select (inverse p)) (select p) (by decide) (inv p)) live (by
      intro w hw
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      exact wm p v)
  have mg : ∀ u : Fin 6, relabel (select (inverse u)) (fullMask 16)=65535 ∧ relabel (select (inverse u)) goal=goal := by decide +kernel
  have setEq : (stock i p.val).toFinset.image (relabel (select (inverse p))) = (stock i 0).toFinset := by
    ext w
    simp [stock,Finset.mem_image,wordRound p]
  rwa [(mg p).1,(mg p).2,setEq] at h
def hashState (k : Nat) (ws : List Nat) :=
  (ws.foldl (fun a b => a + (b+37)*(b+7)*(b+19)) (k*1578365783)) % 4294967291
def hit (k : Nat) (ws : List Nat) :=
  let v := lookupCode (hashState k ws)
  let i := (v-1)/6
  v != 0 && decide (i<N) && budget i == k && Mono.same ws (stock i ((v-1) % 6))
def pass (k : Nat) (ws : List Nat) :=
  decide (k+1 < ws.length) || !dagPartition true ws goal (65535 ^^^ goal) || hit k ws ||
    (decide (ws.length=k+1) && !PackedRect.rectOK1 (ws.map (chartWord chart)))
def one (i : Nat) :=
  SignedMemo.forceWords (stock i 0) fun ws =>
  let go := fun v => !pass (budget i-1) v
  decide ws.Nodup && !ws.contains goal && !(ws.any fun a => ws.any fun b => decide (a<b) &&
    (lcBin 8 ws a b (a &&& b) go || lcBin 8 ws a b (a ||| b) go))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem passStop {fuel k : Nat} {ws : List Nat} (nd : ws.Nodup)
    (lv : LiveWord 65535 goal k 0 ws.toFinset) (le : k≤fuel) (yes : pass fuel ws=true)
    (ref : ∀ i<N, budget i=fuel → ∀ j≤fuel, ¬LiveWord 65535 goal j 0 (stock i 0).toFinset) : False := by
  have sz := (liveWordSize lv).2
  rw [List.toFinset_card_of_nodup nd] at sz
  have cv := dagPartitionLive (directed:=true) (by unfold Masked; decide +kernel : Masked 65535 goal) lv (by simp)
  have tight : ws.length=fuel+1 → PackedRect.rectOK1 (ws.map (chartWord chart))=true := by
    intro eq
    have et : ws.toFinset.card=k+1 := by rw [List.toFinset_card_of_nodup nd]; omega
    exact chartRectangles (by unfold ChartOK; decide +kernel : ChartOK goal chart) nd (kwFromLive lv et)
  have hx : hit fuel ws=true := by
    by_cases eq : ws.length=fuel+1
    · simpa [pass,show ¬fuel+1<ws.length by omega,cv,eq,tight eq] using yes
    · simpa [pass,show ¬fuel+1<ws.length by omega,cv,eq] using yes
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hx
  let v:=lookupCode (hashState fuel ws)-1
  have same := Mono.same_spec hx.2
  exact ref (v/6) hx.1.1.2 hx.1.2 k le (fromAlias (i:=v/6) ⟨v % 6,Nat.mod_lt _ (by decide)⟩ (same ▸ lv))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkSound (nodes : ∀ i<N, one i=true) (d : Nat) :
    ∀ i<N, budget i=d → ∀ j≤d, ¬LiveWord 65535 goal j 0 (stock i 0).toFinset := by
  induction d with
  | zero =>
    intro i inside depth j le v
    obtain rfl : j=0 := by omega
    have check := nodes i inside
    simp only [one,SignedMemo.forceWords_eq,Bool.and_eq_true,Bool.not_eq_true'] at check
    obtain ⟨_,eq,_⟩ := v
    exact (show goal∉stock i 0 by simpa using check.1.2) (List.mem_toFinset.mp (eq ▸ Finset.mem_singleton_self _))
  | succ d ih =>
    intro i inside depth j le v
    have check := nodes i inside
    simp only [one,SignedMemo.forceWords_eq,Bool.and_eq_true,Bool.not_eq_true'] at check
    have nd : (stock i 0).Nodup := of_decide_eq_true check.1.1
    cases j with
    | zero =>
      obtain ⟨_,eq,_⟩ := v
      exact (show goal∉stock i 0 by simpa using check.1.2) (List.mem_toFinset.mp (eq ▸ Finset.mem_singleton_self _))
    | succ j =>
      rcases v with ⟨u,U,a,e,_⟩ | ⟨U,a,b,s,fs,_,_,ab,fresh,tail⟩
      · omega
      have found := lcBinary_moves (n:=8) (check:=fun w => !pass (budget i-1) w) nd ab fs
        (liveWordProper tail _ (Finset.mem_insert_self ..)) (fs ▸ fresh) (by
          intro xs xn eq
          simp only [depth,Nat.add_one_sub_one,Bool.not_eq_true']
          apply Bool.eq_false_iff.mpr
          intro h
          exact passStop xn (eq ▸ tail) (by omega) h ih)
      exact Bool.noConfusion (found.symm.trans check.2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem allChecks : treeBlock 0 N one=true := by
  iterate 6 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootChecks : treeBlock 0 256 (fun i => pass 9 (rootWords roots i))=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem compactFloor : Grade.Floor 65535 roots goal 10 0 := by
  intro k t ht h
  obtain rfl : t=0 := by omega
  by_contra! less
  have mask : ∀ w ∈ insert 0 (insert 65535 roots.toFinset), Masked 65535 w := by
    intro w hw
    exact (show ∀ w∈insert 0 (insert 65535 roots.toFinset), Masked 65535 w by unfold Masked; decide +kernel) w hw
  obtain ⟨j,hj,t,ht,S,sub,lv⟩ := Grade.compress (by unfold properWord; decide +kernel : properWord 65535 goal) mask h
  obtain rfl : t=0 := by omega
  have within : S⊆roots.toFinset := by
    intro w hw
    have pr := liveWordProper lv w hw
    exact (Finset.mem_insert.mp ((Finset.mem_insert.mp (sub hw)).resolve_left pr.1)).resolve_left pr.2
  obtain ⟨i,hi,eq⟩ := rootToken roots S
  rw [Finset.inter_eq_right.mpr within] at eq
  have check := treeBlock_at rootChecks (i:=i) (Nat.zero_le _) (show i<0+256 from hi)
  exact passStop ((rootWordSublist roots i).nodup (by decide +kernel)) (eq ▸ lv) (by omega : j≤9) check
    (checkSound (fun a ha => treeBlock_at allChecks (i:=a) (Nat.zero_le _) ha) 9)
def selectCell (i : Fin 25) : Fin 25 := Fin.ofNat _ (([0,1,3,4,10,11,13,14,15,16,18,19,20,21,23,24] : List Nat).getD i.val 2)
def rawFour : List Nat := [27,27648,884736,28311552,1082369,2164738,8658952,17317904]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rawFloor : Grade.Floor 29223963 rawFour 11871235 10 0 :=
  Grade.floorRelabel selectCell compactFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MonoOrbit
namespace Mono
def n33554431s1023l12R : List Nat := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem monoFull {k : Nat} {S : Finset Nat} (live : LiveWord 33554431 16065763 k 0 S)
    (sub : S⊆n33554431s1023l12R.toFinset) : 12≤k := by
  obtain ⟨i,hi,eq⟩ := rootToken n33554431s1023l12R S
  rw [Finset.inter_eq_right.mpr sub] at eq
  have cv := dagPartitionLive (directed:=true) (by unfold Masked; decide +kernel : Masked 33554431 16065763)
    (show LiveWord 33554431 16065763 k 0 (rootWords n33554431s1023l12R i).toFinset from eq ▸ live) (by simp)
  let ok := fun u => dagPartition true (rootWords n33554431s1023l12R u) 16065763 (33554431 ^^^ 16065763)
  have ck : treeBlock 0 1024 (fun u => !(ok u) || (u==511 || u==1023))=true := by decide +kernel
  have chk := treeBlock_at ck (i:=i) (Nat.zero_le _) (show i<0+1024 from hi)
  have good : ok i=true := cv
  have cases : i=511 ∨ i=1023 := by simpa only [good,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] using chk
  rcases cases with rfl|rfl
  all_goals
    have lb := Grade.atRoot MonoOrbit.rawFloor (eq ▸ live) (by decide +kernel) (by unfold maskedFlat; decide +kernel) (by decide +kernel)
    change 10+2≤k at lb
    omega
end Mono

namespace FreeWire
def smallWords (t i m cap : Nat) (rs : List Nat) : Prop :=
  (33554431 &&& m = m ∧ ¬maskedFlat m 16065763 ∧ restricted m 16065763 ≠ 0 ∧
   11 ≤ t+(flatSet m (rootWords full123883Raw i).toFinset).card + cap ∧
   (((rootWords full123883Raw i).toFinset.image (restricted m)).erase 0) ⊆ rs.toFinset) ∧
   Masked m (restricted m 16065763) ∧ rs.Nodup
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
instance (t i m cap : Nat) (rs : List Nat) : Decidable (smallWords t i m cap rs) :=
  by
  unfold smallWords Masked maskedFlat
  infer_instance
def smallTest (m cap : Nat) (rs : List Nat) (x : Nat) := !(unrun m (restricted m 16065763) cap (rootWords rs x))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem smallApply {t i m cap k : Nat} {rs : List Nat} (ok : smallWords t i m cap rs)
    (h : treeBlock 0 (2^rs.length) (smallTest m cap rs)=true) (bound : k≤11) :
    ¬LiveWord 33554431 16065763 k t (rootWords full123883Raw i).toFinset := by
  apply closeToken t i m cap rs ok.1 _ bound
  apply unfloorCheck ok.2.1 ok.2.2
  intro x hx
  simpa only [smallTest,Bool.not_eq_true'] using treeBlock_at h (i:=x) (Nat.zero_le _) (by simpa using hx)
def smallSpec (i : Nat) : Nat × Nat × List Nat :=
  match i with
  | 991 => (294921,2,[9,32769])
  | 959 => (10250,2,[10,2050])
  | 895 => (12672,2,[384,4224])
  | 767 => (10250,2,[10,2050])
  | 511 => (1048544,6,[992,31744,32736,33824,67648,135296,270592])
  | 1022 => (10250,2,[10,2050])
  | 990 => (294921,2,[9,32769])
  | 958 => (10250,2,[10,2050])
  | 894 => (14798,4,[448,462,2114,6342])
  | 766 => (10250,2,[10,2050])
  | 510 => (912411,5,[27648,27675,33793,67586,270344])
  | 1021 => (10560,2,[320,2112])
  | 989 => (295200,2,[288,32800])
  | 957 => (10560,2,[320,2112])
  | 893 => (12672,2,[384,4224])
  | 765 => (10560,2,[320,2112])
  | 509 => (913248,5,[27648,28512,33824,67648,270592])
  | 1019 => (10250,2,[10,2050])
  | 987 => (101376,2,[3072,33792])
  | 955 => (10250,2,[10,2050])
  | 891 => (12672,2,[384,4224])
  | 763 => (10250,2,[10,2050])
  | 507 => (912411,5,[27,27675,33793,67586,270344])
  | 1015 => (294921,2,[9,32769])
  | 983 => (294921,2,[9,32769])
  | 951 => (101376,2,[3072,33792])
  | 887 => (393600,2,[384,131200])
  | 759 => (294921,2,[9,32769])
  | 503 => (912411,5,[27,27648,33793,67586,270344])
  | 1007 => (16235535,6,[15,15360,491520,1082369,2164738,4329476,7576583])
  | 975 => (7576583,5,[7,7168,229376,2164738,3247107])
  | 943 => (7576583,5,[7,7168,229376,1082369,3247107])
  | 879 => (16235535,6,[15,15360,491520,1082369,2164738,7576583])
  | 751 => (14694862,5,[14,448,14336,2099266,4198532])
  | 495 => (33553439,7,[31,31744,1015808,1082369,2164738,4329476,8658952])
  | _ => (0,0,[])
def threeRoots : List Nat := [495, 503, 507, 509, 510, 511, 751, 759, 763, 765, 766, 767, 879, 887, 891, 893, 894, 895, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 1007, 1015, 1019, 1021, 1022]
theorem smallApplyHigher {t u i m cap k : Nat} {rs : List Nat} (ok : smallWords t i m cap rs)
    (tu : t ≤ u) (h : treeBlock 0 (2^rs.length) (smallTest m cap rs)=true) (bound : k≤11) :
    ¬LiveWord 33554431 16065763 k u (rootWords full123883Raw i).toFinset := by
  obtain ⟨⟨sm,flat,nz,charge,sub⟩,other⟩ := ok
  apply closeToken u i m cap rs ⟨sm,flat,nz,by omega,sub⟩ _ bound
  apply unfloorCheck other.1 other.2
  intro x hx
  simpa only [smallTest,Bool.not_eq_true'] using treeBlock_at h (i:=x) (Nat.zero_le _) (by simpa using hx)
theorem manyNegative {i k t : Nat} (ht : 3 ≤ t) (hi : i∈threeRoots) (hk : k≤11) :
    ¬LiveWord 33554431 16065763 k t (rootWords full123883Raw i).toFinset := by
  apply smallApplyHigher (t:=3) (m:=(smallSpec i).1) (cap:=(smallSpec i).2.1) (rs:=(smallSpec i).2.2) _ ht _ hk
  · simp only [threeRoots,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals as_aux_lemma => decide +kernel
  · simp only [threeRoots,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals iterate 3 (all_goals apply splitBlock)
    all_goals as_aux_lemma => decide +kernel
end FreeWire

namespace SignedWalk
open SignedMemo
def probe (k t : Nat) (ws : List Nat) := CutFast.lcUFast 156 (fun _ fuel n v => CutFast.forcedOK fuel n v) k t [] ws
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem probeSound {fuel k t : Nat} {ws : List Nat} (nd : ws.Nodup) (v : LiveWord (lcMask 156) (lcGoal 156) k t ws.toFinset) (le : k≤fuel) : probe fuel t ws=true := by
  exact CutFast.lcUSearchToUFast (CutFast.lcUSearchSound (fun _ {_ _ _ _} xn xl cap => CutFast.forcedOKLive xn xl cap) [] nd v le)
def passes (bank : Nat → State) (place : Nat → Nat) (size k t : Nat) (ws : List Nat) :=
  SignedMemo.passes bank place size k t ws || !(probe k t ws)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem passSound {bank place size k t ws} (nd : ws.Nodup)
    (ref : ∀ i<size, (bank i).1=k → (bank i).2.1=t → ∀ j≤k, ¬LiveWord (lcMask 156) (lcGoal 156) j t (bank i).2.2.toFinset)
    (pass : passes bank place size k t ws = true) :
    ∀ j≤k, ¬LiveWord (lcMask 156) (lcGoal 156) j t ws.toFinset := by
  rcases Bool.or_eq_true_iff.mp pass with cached|localSearch
  · exact SignedMemo.passSound nd ref cached
  · intro j le run
    have pos := probeSound nd run le
    simp [pos] at localSearch
abbrev one  := SharedProbe.one passes
abbrev row  := SharedProbe.row passes
abbrev piece  := SharedProbe.piece passes
theorem valid : SharedProbe.Valid passes := fun nd ref hit => passSound nd ref hit
theorem rows {bank place N i} (proved : ∀ a<12, row bank place N i a=true) :
    one bank place N i=true :=
  SharedProbe.rows proved
theorem sound {bank place size}
    (all : ∀ i<size, one bank place size i = true) :
    ∀ k i, i<size → (bank i).1 = k → ∀ j≤k, ¬LiveWord (lcMask 156) (lcGoal 156) j (bank i).2.1 (bank i).2.2.toFinset :=
  SharedProbe.sound valid all
end SignedWalk

namespace Walk511p5
def sw0 : Array Nat := #[0,0x4000,0xa003,0xc003,0x10000,0x1e003,0x2001c,0x3401c,0x3c01f,0x3e01f,0x140060,0x1fe07f,0x200025,0x4008a,0x482010,0xfea0bf,0xa00180,0xb7c1ef,0xfbe175,0xdfe1da,0xe3e19f,0xfce1e3,0xff01fc,0xffe1ff,0x200,0xe203,0x3021c,0x225,0x1c0260,0x20e227,0x23023d,0x3c0265]
def sw1 : Array Nat := #[0xe003a5,0x400,0xe403,0x3041c,0x48a,0x4e48b,0x7049e,0x1c04ea,0xe00580,0xe4058a,0x200625,0x4068a,0x800,0x810,0x3081c,0x82810,0x402810,0x480810,0x486810,0x48e813,0x4b281c,0x5c0870,0x5c2870,0xe80990,0xe82990,0x200a25,0x200a35,0x482a10,0x682a35,0x68ea37,0x7c2a75,0xe82bb5]
def sw2 : Array Nat := #[0x40c8a,0x40c9a,0x482c10,0x4c2c9a,0x4cec9b,0x5c2cfa,0xec2d9a,0x1000,0x1c1060,0x1140,0x5140,0x11140,0x1d143,0x1f143,0x3515c,0x3f15f,0x1d5160,0xe01180,0xe151c0,0x201225,0x15340,0x4148a,0x15540,0x483810,0x15940,0x1fcaea3,0x1fe0ebc,0x1feaebf,0x1feeebf,0x1ffaebf,0x1b3d365,0x197d5ca]
def sw3 : Array Nat := #[0x117d66f,0x117f66f,0x1a3d78f,0x1a3f78f,0x1b4d7e3,0x1b717ec,0x1b7d7ef,0x1b7f7ef,0x11bfa75,0x1e3fb15,0x1f8fb61,0x1fb1b74,0x1fbfb75,0x1fffb75,0x11ffc5a,0x1c3fd9a,0x1dcfdc2,0x1df1dd8,0x1dffdda,0x1fffdda,0x100fe03,0x1031e1c,0x11c1e60,0x11ffe7f,0x1201e25,0x1041e8a,0x1483e10,0x15ffe7f,0x1015f40,0x1febebf,0x1e01f80,0x1e3ff9f]
def sw4 : Array Nat := #[0x1ebff9f,0x1fc1fe0,0x1fcffe3,0x1ff1ffc,0x1ff3ffc,0x1ff5ffc]
def sw (i : Nat) : Nat := (if i<64 then (if i<32 then sw0 else sw1) else (if i<96 then sw2 else (if i<128 then sw3 else sw4)))[i % 32]?.getD 0
def salt0 : Array Nat := #[19,41,0,25,40,0,7,2,4,17,21,31,1,34,0,7,0xa3,81,0,48,44,30,0,15,94,66,2,73,37,49,41,57]
def salt1 : Array Nat := #[0x73,57,0,3,0,48,5,15,26,3,39,13,8,30,0x8d,10,23,64,50,1,4,14,27,1,41,5,0x6c,44,5,46,0x81,9]
def salt2 : Array Nat := #[14,0,0x6a,8,36,30,6,67,37,24,20,50,15,3,24,89,33,1,10,50,0,1,34,58,0,12,28,22,2,0,3,45]
def salt3 : Array Nat := #[3,0,0,4,6,56,0x87,0xa3,4,0,0x185,8,0,31,11,2,50,10,78,0x65,26,1,5,5,14,0,27,71,10,1,18,0]
def salt4 : Array Nat := #[4,7,23,8,1,17,0,24,5,5,0,0,16,9,3,63,91,7,7,2,7,2,1,12,17,4,63,16,0xc6,8,10,0x198]
def salt5 : Array Nat := #[4,32,0x131,0x6a,43,21,19,4,4,31,41,12,0,62,26,43,8,0x65,3,4,7,42,27,98,1,40,49,5,2,8,50,35]
def salt6 : Array Nat := #[0x91,11,1,13,0,63,2,9,8,0,74,29,2,23,51,18,37,4,0,0xb4,50,30,17,33,58,5,0,0,22,12,0xbf]
def salt (i : Nat) : Nat := (if i<96 then (if i<32 then salt0 else (if i<64 then salt1 else salt2)) else (if i<160 then (if i<128 then salt3 else salt4) else (if i<192 then salt5 else salt6)))[i % 32]?.getD 0
def sr0 : Array Nat := #[0,0x419b5ed9,0x3c0ff2e9,0x1b0f5e69,0x3f366bd9,0x2d9d13d7,0x36eed9,0x1fdde9,0x3ab66bd9,0x3a9b5e69,0x3f3b78e9,0x361c5dd9,0x22134f28,0xffeea,0x195fa9,0,0x3604ef99,0x4121df59,0x117ba9,0x2d3f99,0x24bf98,0x3ab604eb18,0x218bdbd9,0x3f9e5ed9,0x3926f799,0x331b5ed9,0x39271c1558,0x3c1e53e9,0x3904f759,0x357f59,0x27bfa9,0x3a273b69]
def sr1 : Array Nat := #[0x26989f98,0x27229b0e68,0x1684db28,0x27199fa9,0x3926b799,0x219055e9,0x41a1df99,0x1f9055e9,0x3fba84fa18,0x27219f69,0x331c5dd9,0x1e13cee9,0x3c366bd9,0x3913e7d9,0x1b5eea,0x3fbafad9,0x391b5ed9,0x1c135d69,0x3fa73e59,0x3919d799,0x3b9c5dd9,0x41a71c1d58,0x1b19dea9,0x3f84fe99,0x1e8f5728,0x41253f59,0x3910f3d9,0x41ff9a,0x2d9035d9,0x225fa9,0x3619cf99,0x3a366f99]
def sr2 : Array Nat := #[0x22dee9,0x1b0bdbd9,0x3aa6bf29,0x3c1b0ed2a8,0x3a1071e9,0x1994934d28,0x3326bf99,0x3fbc7ad9,0x3f2dbdd9,0x387f59,0x3b3a7aa9,0x3ba6bf99,0x1c13ece9,0x419e5f99,0x3f9076d9,0x271b1f69,0x3a1c59e9,0x215be9,0x3619df99,0x3b93edd9,0x1077ea,0x3fbcfad9,0x13efea,0x3aba13ea28,0x3afbea,0x3b8c79d9,0x273f6a,0x3dfdd9,0x3fba7e99,0x34efd9,0x3f7bea,0x3ab35f59]
def sr3 : Array Nat := #[0x5fbd9,0xdf7d9,0x198bfb99,0x2693aee9,0x38ff99,0x4198df99,0x3b19dea9,0x1b0edea9,0x3a84fb29,0x27bf69,0x4ffaa,0x27199f69,0x3604ef59,0x1e0bdbd9,0x2c9b1e58,0x391b76d9,0x7fbd9,0x3fa77e59,0x3fa1eed9,0x26999fa9,0x3301df99,0x411e5f59,0x199075a9,0x2eadbf59,0x39f5d9,0x2d8c3bd9,0x36276f59,0x31271b1e58,0x315fd9,0x41907799,0x3f84fe59,0x1e77ea]
def sr4 : Array Nat := #[0x168dd1d7,0xbfbda,0x18df99,0x2719bf29,0x3926b7d9,0x419e7799,0x3a93ee69,0x3eadbbd9,0x3313eed9,0xffaa,0x3f94fcd9,0x2d7f99,0x3ba6bd99,0x418ffe99,0x36272f59,0x1e1055e9,0x3b9e5dd9,0x419b5f99,0,0x41107759,0x297dea,0x271e3769,0x3a7faa,0x3aba7b29,0x3775d9,0,0xdf5d9,0x2d9c1dd9,0,0x3aa6bba9,0x3b366bd9,0x419c5f99]
def sr5 : Array Nat := #[0x1573e9,0x2bdbe9,0x17dfd9,0x27103769,0x41107559,0x41bafb99,0x3fa71c1c58,0x1993cee9,0x411e7759,0x3b93eed9,0x3d7bea,0x277f6a,0x41a73f19,0x1f9c55e9,0x3fbb7ad9,0x23134d68,0,0x4104ff19,0x1f0f5668,0x3ba71b1c58,0x41bf7d99,0xbffda,0x100bf3d9,0x25bfd9,0x271f9c1568,0x271e1f69,0x1c0bdbd9,0x3cfbea,0x1aded8,0x1bddd8,0x4113ef59,0x3f1b5ce9]
def sr6 : Array Nat := #[0x271c1f69,0x100bf1d9,0x3a9071e9,0x2d9c5dd9,0x3a271c1968,0x39137759,0x14fdea,0x6fbd9,0xb7bd9,0x2d93aed9,0x41bf7b99,0,0x235de9,0x2d3fd9,0x27103569,0x138bebd9,0x2cbfd9,0x3b3a1c58a8,0xb84fb99,0x36271c0d58,0,0x30ddd8,0x2d999f99,0x3a3973d9,0x1c04dd69,0x3b90f9d9,0x1004f5a9,0x41907599,0x2ff29,0x413f7d59,0x1c0bd9d9,0x273f48]
def sr7 : Array Nat := #[0x3ba73dd9,0x361c6dd9,0x3e7bea,0x3f273d69,0x413a7f19,0x9fbd9,0x270bbf59,0x271c1d69,0x2b3be9,0x3ab9f1d8,0x3f0bf9d9,0x3b7bea,0x107dea,0x4193ef99,0x3c2dbbd9,0x271c199d28,0x3f92fe99,0x4ff6a,0x29f3e9,0x1e0bf3d9,0x2704bf29,0x2d9b5ed9,0x3f335dd9,0x2e169b97,0x2a3be9,0,0x1ff99,0x1edfa9,0x3f3b19d8a8,0x139065e9,0x1c04dda9,0]
def sr8 : Array Nat := #[0x3a0bfb99,0x3a1075a9,0x330c5bd9,0xafbd9,0xd84f598,0x2d90bbd9,0x4184ff19,0x41a1ef99,0x37f59,0x77bd9,0x253fd9,0xf0ef729,0x23fbea,0x3b271c1c68,0x3916d3d8,0x3ca24ba8,0x1c13cee9,0x126fd9,0x3f26bba9,0x2d9b3ed9,0x3c9c59e9,0x3e2939e9,0x3c198fd2a8,0x3621cfd9,0x250c3b58,0x3f9c7cd9,0x411b5ed9,0x13eec8,0x97bd9,0x15ebe9,0x185fd9,0x3a9c59e9]
def sr9 : Array Nat := #[0x3b9b7cd9,0x2721af69,0,0x218bebd9,0x1312ef29,0x3ba6bdd9,0x3c1ed3a8,0x3aba107128,0xb84fb59,0x1004f569,0x279c1d68,0x3fa1ded9,0x247ae9,0x3a8df1d8,0x3f3a79a9,0,0x41ffda,0x1479e9,0x3b3afa69,0x271c5d69,0x3b2dbed9,0x219065e9,0x41a71c1d18,0x271b0b9a58,0x1b0bded9,0x407ed9,0,0x3a273f29,0x3ab66f59,0xf8f7669,0x21efea,0x3f271b1a68]
def sr10 : Array Nat := #[0x1c7dea,0x4119df19,0x1884df18,0x3b99dd99,0x361b4fd9,0x268bfb99,0x33269f99,0,0x12ffaa,0x2726bf29,0x3d1a5b69,0x360f6f59,0x31271e58,0x391b56d9,0x3fbafe59,0x271c0b9958,0,0x1a7f6a,0x366fda,0x199057a9,0x271004b528,0x167bea,0,0x41bb7b99,0x411c5dd9,0x3a99dba9,0x3619ef99,0x4121ef59,0x3f8f7e59,0x3f8efe99,0x419075d9,0x16924ad7]
def sr11 : Array Nat := #[0x3f937e59,0x18dfd9,0x411c5d59,0x4126bf99,0x417f5a,0x36efd9,0x1993cfa9,0x271c049d28,0x360eef99,0x411b7e59,0x3313ced9,0x2c3be9,0x419b7e99,0x271c101568,0x2701bf18,0x37fed9,0x2510bb58,0x2693aea9,0x20cbe8,0x2e969b57,0x27a71b1e28,0x3b1071e9,0x198fdea9,0x177b69,0x3f19dba9,0x3aae3b98,0x3ab973d9,0x269b5ea9,0x3f985ed9,0x206be9,0x16dbe9,0x198bdb99]
def sr12 : Array Nat := #[0x3bba79d9,0x3f99fe99,0x347dd9,0x39f7d9,0,0x269b1ee9,0x27a6bf29,0x3fa73f59,0x3310dbd9,0x27b69,0x33271fd9,0x137f6a,0x317ed9,0x3f3973d9,0x4126bf59,0x337fda,0,0x3a271c1d28,0x30271c1d58,0x41a6bf99,0x3f9b5ed9,0x3c0f7369,0x1b5fea,0,0xeffaa,0x3904f799,0x4113eed9,0x271b1ee9,0x1b0bfad9,0x28f9e9,0x3ca349e8,0x3b26bba9]
def sr13 : Array Nat := #[0,0x3c1f52e8,0,0xb7f99,0x25bf99,0x39273759,0x2f5fd9,0x3c99dba9,0x3a9c5d69,0x1c1312cd28,0x3c94e9e9,0xf7f6a,0x2719df29,0,0x3a2dbbd9,0x3b1c5ce9,0x3b1c59e9,0,0x271c138d68,0x2713aee9,0x1f5ee9,0x361c4fd9,0x2523bb58,0x7feb,0x397fda,0x42ff99,0x361065d9,0x2e3fd9,0,0x268bbbd9,0x3a397799,0x3b96d9d8]
def sr14 : Array Nat := #[0x271b3e69,0x3aff6a,0,0,0,0,0x2d99bf99,0x419c5dd9,0x271384ae28,0,0x3913e6d9,0x3b9684d917,0x3b3aa6ba28,0,0x3b26bea9,0x2d969bd8,0x311b5ed9,0x3f9074d9,0x360c6bd9,0x3f93eed9,0x2d96849b17,0x41937f19,0x41baff19,0x3b9b5ed9,0x41a71b1e58,0x1994dda9,0x331075d9,0x2d8fbed9,0x1d53e8,0x2d9e1fd9,0x3f9c5ed9,0x3a1b5ae9]
def sr15 : Array Nat := #[0x3d1e53e9,0x3fbf7cd9,0x33273f59,0,0x17f99,0x1c12dda9,0x3b271c1968,0x3a926ad8,0x3bffda,0x3ffeda,0x3b335ed9,0x3f366dd9,0x33139044d8,0,0x1ddbe9,0x2d26bf99,0x410eff19,0x30271d58,0x1204ee98,0x3f9c5cd9,0x3626af99,0x3f8c7ad9,0,0,0x3a8bfb59,0x3a907569,0,0x3b9e75d9,0x2ebfd9,0x3b8ffcd9,0x33269fd9,0x1b1055e9]
def sr16 : Array Nat := #[0x3b9075d9,0x26939024a8,0x130bfb59,0x2da19fd9,0x19dfea,0x2d9037d9,0x1cf3e9,0,0x3ba73f59,0x269c3da9,0x3b19dba9,0x4199df99,0x361c4dd9,0x3c92eba9,0x418f7f19,0x3fa6be99,0x198f8f5628,0x3b3973d9,0,0x3914f5d9,0x2dffda,0x1075ea,0x271c1de9,0x2d9b1ed9,0x5fdd9,0x3cb973d9,0xf0bfb59,0xe8bfb99,0,0,0x271c1b1c68,0x3f7dea]
def sr17 : Array Nat := #[0x1c5fea,0x3777d9,0x3b9b5cd9,0x392737d9,0,0x26a19fa9,0,0x7fc9,0x199055e9,0x287eea,0x2d9e37d9,0,0xc7bea,0x3ba73d59,0x57ed9,0,0x263f98,0x32ff99,0x36271b0e58,0x3f2dbbd9,0x67bd9,0x3f3bf9d9,0x269b1fa9,0x2cff59,0x3bba84f918,0x1c5dea,0x4196db98,0x3f3af969,0x3626ef99,0x2cbf59,0x3aadbbd9,0x2d84bf99]
def sr18 : Array Nat := #[0x1c19dda9,0x3b84fd99,0,0,0,0,0x307dd9,0,0x3b3976d9,0x3ca1cbe9,0x2713af69,0x3ab6ead8,0x2d93afd9,0x3bbaf9d9,0x3912f799,0x47f18,0x26bfaa,0x4116db58,0x13feea,0x3c0ef3a9,0,0,0x410ffe59,0x2193cee9,0x3a271b1a68,0,0,0,0x36272fd9,0x391c75d9,0x269e1fa9,0x1b1056e9]
def sr19 : Array Nat := #[0x29283ce9,0x3c3bf9d9,0x3a13eae9,0x3cbbf9d9,0x253f59,0x411b5e59,0x3aad84bb18,0xaff59,0x419b5e99,0,0xf8bfad9,0x335fda,0x3bba7d99,0x3101de98,0x39277759,0x3a2dbf99,0x3c7bea,0,0,0,0,0,0x87dd9,0x3c936b69,0x3b93ecd9,0x3cadbbd9,0,0x3319df99,0x315ed9,0x1c1055e9,0,0x3610ebd9]
def sr20 : Array Nat := #[0x418c7b99,0x1c0bddd9,0xe7ae9,0x3fa73ed9,0x3d2dbbd9,0x35ff99,0x1e1a5769,0x198f5f29,0x3b84fd59,0x1b0bdad9,0x2d84bf59,0x19935f29,0,0x4096db17,0x3b97ddd9,0x1b13cee9,0x3921d7d9,0x3ba77d59,0x417fda,0x2ea3bb58,0x361b6ed9,0x269037a9,0x26ffaa,0x3a9b04da28,0x279b1e68,0x1075c8,0x271b199e28,0x3c9c12c9a8,0x3a99df29,0x3f99de99,0x1c13cde9,0x271b1e69]
def sr21 : Array Nat := #[0x13eeea,0x2aebe9,0x2c9c1d58,0x269e37a9,0x1492eda9,0x41a7bf18,0x2f6fd9,0x34eed9,0x331e57d9,0x3f90fad9,0x419c5d99,0x413f7b59,0x3919df99,0x1e1c55e9,0x19dfaa,0x4126bf19,0x2293cee9,0x3c9994c9a8,0x257f59,0x3ff29,0x8fbd9,0x2da08bd7,0x273fea,0x2693afa9,0x3b366ed9,0x413c7b59,0x2e3f99,0x3ab97759,0x427f99,0x391b57d9,0x3f273b69,0x3aa53b58]
def sr22 : Array Nat := #[0x3ba1edd9,0x3a9b5ae9,0x2da73f59,0x41bc7b99,0x3a1b5ea9,0x3f26bda9,0x2fb28,0x413afb59,0x3b2dbbd9,0x413cfb59,0x2d94bdd9,0x3fa6bed9,0x1993eea9,0x3f3aa6b928,0x3aba1b5a28,0x2fdfd9,0x10fbea,0x2084cb27,0,0x269c1fa9,0x2da1afd9,0x3d21cbe9,0x1e13e6e9,0x270bbb59,0x3fffda,0x271b5e69,0x3919f799,0x41a71b1e18,0x3ab35bd9,0x41bcfb99,0x4113ee59,0x391e57d9]
def sr23 : Array Nat := #[0x3a1c5da9,0x2da3bbd9,0x219b4ee9,0x413d7b59,0x3e283ae9,0x4193ee99,0x1b04de69,0x31ded8,0x1b7eea,0x271b101668,0,0x3304df99,0x33dfd9,0,0xf8ef6a9,0x268bbb99,0x3f1b5ae9,0x3bbb7cd9,0,0x331055d9,0x27a73f29,0x3aba1c5928,0,0x3626afd9,0x3c1b5ae9,0x11fb69,0x367fda,0x40ff99,0x1b04dea9,0x41273f59,0x3b92fd99,0x4110fb59]
def sr24 : Array Nat := #[0x3a93eae9,0x1e0f5769,0x139066e9,0x138bead9,0x4190fb99,0x3977da,0x301c5dd9,0x3b8df5d9,0x3f13eae9,0x139064e9,0x3a366bd9,0x3713e4d8,0x2d9c3dd9,0x3b7eea,0x349064d8,0x32df99,0x4194fd99,0x2d99df99,0x26a1afa9,0x269035a9,0x1384eea9,0x327f59,0x219a4f69,0x4114fd59,0x3a335f99,0x305fd9,0x3a9c04d928,0x2713ae69,0x2d92bf99,0x3fba7ad9,0x270bbbd9,0x148bf9d9]
def sr25 : Array Nat := #[0x413e7b59,0x3f271b1c68,0x41a73f99,0x1b01de98,0x3f19dda9,0x413b7b59,0x271035e9,0x2d963bd9,0xcfba9,0x2ff7d9,0x269c5da9,0x40bafb18,0,0,0xa7ed9,0x3001dd98,0,0x2ebf59,0x410c7b59,0,0,0,0x229b4ee9,0x271b049e28,0x3ba1ddd9,0,0x22eee9,0,0x3304df59,0x271b138e68,0,0]
def sr26 : Array Nat := #[0,0x3a13eea9,0x3f9075d9,0x126ed9,0,0x3f3975d9,0x3616cbd8,0x1c01dd98,0x21934f69,0xd7b69,0,0x3b273b69,0x3ab904f318,0x4193906498,0x41a77f19,0x390c73d9,0,0x361e4fd9,0x41a73f59,0x391c57d9,0xa7bd9,0x3f96dad8,0x40ff59,0x391c55d9,0x3bbafd59,0x4123fb59,0x3aadbf59,0x41bb7e99,0x1b1074e9,0x3a7bea,0x3f3a1b58a8,0x21dfea]
def sr27 : Array Nat := #[0x2d8f3f59,0x33271f59,0x2d933f59,0x1384ee69,0x413b7e59,0x14936d69,0x1ff5e9,0x305dd9,0x13900be0d8,0x2eff59,0x3f9684da17,0x41a3fb99,0x2ca73f59,0x4113906458,0x269035e9,0,0x3a271b1e28,0x3b8f7d59,0x2713902468,0x411c7d59,0x3a04fb29,0x3b1074e9,0x419c7d99,0x27269b1e28,0x360feed9,0x411075d9,0x3b8efd99,0x3b273e69,0x3b937d59,0,0x2dbfda,0x3321cfd9]
def sr28 : Array Nat := #[0x3bfdda,0x3f13ece9,0x3b99fd99,0x128bfb99,0,0x361b4ed9,0x3c19dba9,0x27f6a,0x1b0f0ed628,0x26bfea,0x27a71c1d28,0x3aaebb58,0x270bfb59,0,0x27189f58,0x41167b59,0x361e67d9,0x269c1de9,0x3f926ed9,0x27269c1d28,0x3b0bfad9,0x3fa6bf99,0x3921e7d9,0x3b9b5dd9,0x3f9e76d9,0x361067d9,0x2d833f59,0x2d8ebf99,0x271c3d69,0x41a5bf99,0x4119df99,0x3f9c5dd9]
def sr29 : Array Nat := #[0x4193eed9,0x1c0bf9d9,0x19ffaa,0,0x4112ff19,0x269b3ea9,0x413a7b59,0x1c1b5ce9,0x1d04d327,0x1e5fea,0x1a0bfb59,0x41ba7b99,0x39271b1658]
def sr (i : Nat) : Nat := (if i<480 then (if i<224 then (if i<96 then (if i<32 then sr0 else (if i<64 then sr1 else sr2)) else (if i<160 then (if i<128 then sr3 else sr4) else (if i<192 then sr5 else sr6))) else (if i<352 then (if i<288 then (if i<256 then sr7 else sr8) else (if i<320 then sr9 else sr10)) else (if i<416 then (if i<384 then sr11 else sr12) else (if i<448 then sr13 else sr14)))) else (if i<704 then (if i<576 then (if i<512 then sr15 else (if i<544 then sr16 else sr17)) else (if i<640 then (if i<608 then sr18 else sr19) else (if i<672 then sr20 else sr21))) else (if i<832 then (if i<768 then (if i<736 then sr22 else sr23) else (if i<800 then sr24 else sr25)) else (if i<896 then (if i<864 then sr26 else sr27) else (if i<928 then sr28 else sr29)))))[i % 32]?.getD 0
def dil0 : Array Nat := #[0,1,0x1000,0x1001,0x1000000,0x1000001,0x1001000,0x1001001,0x1000000000,0x1000000001,0x1000001000,0x1000001001,0x1001000000,0x1001000001,0x1001001000,0x1001001001]
def dil (i : Nat) : Nat := dil0[i % 32]?.getD 0
def decodeWord (c : Nat) :=
  let lo := ((dil (c % 16)) ||| ((dil ((c>>>4) % 16))<<<48) ||| ((dil ((c>>>8) % 16))<<<96) ||| (((c>>>12) % 2)<<<144))*4095
  lo ||| (((c>>>13)*((0x1001001 <<< 60 ||| 0x1001001001001) <<< 60 ||| 0x1001001001001))<<<156)
def pins : List Nat := (rootWords full123883Bank 511)
def slot (x : Nat) := ((x/223)+salt (x % 223)) % 941
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | j+1,x => if x=0 then [] else decodeWord (sw (x % 256)) :: unpack j (x/256)
def bank (i : Nat) : SignedMemo.State :=
  let v := sr i
  (v % 16,(v/16) % 4,unpack 12 (v/32768) ++ rootWords pins ((v/64) % 512))
def rowTest (x : Nat) := SignedWalk.row bank slot 941 (x/12) (x % 12)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block0 : treeBlock 0 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block384 : treeBlock 384 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block768 : treeBlock 768 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block1152 : treeBlock 1152 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block1536 : treeBlock 1536 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block1920 : treeBlock 1920 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block2304 : treeBlock 2304 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block2688 : treeBlock 2688 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block3072 : treeBlock 3072 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block3456 : treeBlock 3456 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block3840 : treeBlock 3840 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block4224 : treeBlock 4224 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block4608 : treeBlock 4608 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block4992 : treeBlock 4992 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block5376 : treeBlock 5376 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block5760 : treeBlock 5760 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block6144 : treeBlock 6144 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block6528 : treeBlock 6528 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block6912 : treeBlock 6912 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block7296 : treeBlock 7296 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block7680 : treeBlock 7680 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block8064 : treeBlock 8064 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block8448 : treeBlock 8448 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block8832 : treeBlock 8832 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block9216 : treeBlock 9216 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block9600 : treeBlock 9600 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block9984 : treeBlock 9984 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block10368 : treeBlock 10368 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block10752 : treeBlock 10752 384 rowTest=true := by
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem block11136 : treeBlock 11136 156 rowTest=true := by
  iterate 6 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel
theorem allRows : treeBlock 0 11292 rowTest=true := (@treeBlock_merge 0 5760 5532 rowTest (@treeBlock_merge 0 2688 3072 rowTest (@treeBlock_merge 0 1152 1536 rowTest (@treeBlock_merge 0 384 768 rowTest block0 (@treeBlock_merge 384 384 384 rowTest block384 block768)) (@treeBlock_merge 1152 768 768 rowTest (@treeBlock_merge 1152 384 384 rowTest block1152 block1536) (@treeBlock_merge 1920 384 384 rowTest block1920 block2304))) (@treeBlock_merge 2688 1536 1536 rowTest (@treeBlock_merge 2688 768 768 rowTest (@treeBlock_merge 2688 384 384 rowTest block2688 block3072) (@treeBlock_merge 3456 384 384 rowTest block3456 block3840)) (@treeBlock_merge 4224 768 768 rowTest (@treeBlock_merge 4224 384 384 rowTest block4224 block4608) (@treeBlock_merge 4992 384 384 rowTest block4992 block5376)))) (@treeBlock_merge 5760 2688 2844 rowTest (@treeBlock_merge 5760 1152 1536 rowTest (@treeBlock_merge 5760 384 768 rowTest block5760 (@treeBlock_merge 6144 384 384 rowTest block6144 block6528)) (@treeBlock_merge 6912 768 768 rowTest (@treeBlock_merge 6912 384 384 rowTest block6912 block7296) (@treeBlock_merge 7680 384 384 rowTest block7680 block8064))) (@treeBlock_merge 8448 1536 1308 rowTest (@treeBlock_merge 8448 768 768 rowTest (@treeBlock_merge 8448 384 384 rowTest block8448 block8832) (@treeBlock_merge 9216 384 384 rowTest block9216 block9600)) (@treeBlock_merge 9984 768 540 rowTest (@treeBlock_merge 9984 384 384 rowTest block9984 block10368) (@treeBlock_merge 10752 384 156 rowTest block10752 block11136)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem root511t2 (j : Nat) (hj : j≤11) : ¬LiveWord (lcMask 156) (lcGoal 156) j 2 (rootWords full123883Bank 511).toFinset := by
  have ok (i : Nat) (hi : i<941) : SignedWalk.one bank slot 941 i=true := by
    apply SignedWalk.rows
    intro a ha
    have out := treeBlock_at allRows (i:=i*12+a) (Nat.zero_le _) (by omega)
    simpa only [rowTest,show (i*12+a)/12=i by omega,show (i*12+a) % 12=a by omega] using out
  have base := SignedWalk.sound ok 11 439 (by decide) (by decide +kernel) j hj
  have hs : (bank 439).2.2.toFinset = (rootWords full123883Bank 511).toFinset := by decide +kernel
  have ht : (bank 439).2.1=2 := by decide +kernel
  rwa [hs,ht] at base
end Walk511p5

namespace FreeWire
def twoSeeds : List Nat := [503, 509, 510, 751, 759, 765, 766, 767, 879, 887, 893, 894, 895, 943, 951, 955, 957, 958, 959, 1007, 1015, 1021, 1022]
def availableSeeds : List Nat := [503, 509, 510, 751, 759, 765, 766, 767, 879, 887, 893, 894, 895, 943, 951, 955, 957, 958, 959, 1007, 1015, 1021, 1022]
theorem twoOrbitPhysical {i k : Nat} (direct : ∀ j ∈ availableSeeds, ¬ LiveWord 33554431 16065763 k 2 (rootWords full123883Raw j).toFinset)
    (case495 : ¬ LiveWord 33554431 16065763 k 2 (rootWords full123883Raw 495).toFinset)
    (case511 : ¬ LiveWord (lcMask 156) (lcGoal 156) k 2 (rootWords full123883Bank 511).toFinset)
    (mem : i ∈ ([495, 503, 507, 509, 510, 511, 751, 759, 763, 765, 766, 767, 879, 887, 891, 893, 894, 895, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 1007, 1015, 1019, 1021, 1022, 1023] : List Nat)) (cap : k≤11)
    (raw : LiveWord 33554431 16065763 k 2 (rootWords full123883Raw i).toFinset)
    (pack : LiveWord (lcMask 156) (lcGoal 156) k 2 (rootWords full123883Bank i).toFinset) : False := by
  by_cases entry : i∈availableSeeds
  · exact direct i entry raw
  have left : ∀ x∈([495, 503, 507, 509, 510, 511, 751, 759, 763, 765, 766, 767, 879, 887, 891, 893, 894, 895, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 1007, 1015, 1019, 1021, 1022, 1023] : List Nat), x∉availableSeeds → x∈([495, 507, 511, 763, 891, 975, 983, 987, 989, 990, 991, 1019, 1023] : List Nat) := by decide +kernel
  have which := left i mem entry
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case495 raw
  · exact direct 503 (by decide +kernel) (flipRaw (by decide +kernel) raw)
  · exact case511 pack
  · exact direct 759 (by decide +kernel) (flipRaw (by decide +kernel) raw)
  · exact direct 887 (by decide +kernel) (flipRaw (by decide +kernel) raw)
  · exact direct 943 (by decide +kernel) (flipRaw (by decide +kernel) raw)
  · exact direct 955 (by decide +kernel) (flipRaw (by decide +kernel) raw)
  · exact direct 951 (by decide +kernel) (flipRaw (by decide +kernel) raw)
  · exact direct 957 (by decide +kernel) (flipRaw (by decide +kernel) raw)
  · exact direct 958 (by decide +kernel) (flipRaw (by decide +kernel) raw)
  · exact direct 959 (by decide +kernel) (flipRaw (by decide +kernel) raw)
  · exact direct 1015 (by decide +kernel) (flipRaw (by decide +kernel) raw)
  · exact TightProject.noFullTwo cap raw
def mapWord (f : Fin q → Fin q) (m w : Nat) := norm (relabel f m) (relabel f w)
theorem mapNorm (f : Fin q → Fin q) (m w : Nat) :
    mapWord f m (norm m w)=mapWord f m w := by
  unfold mapWord
  rcases le_total w (m ^^^ w) with le|le
  · rw [show norm m w=w from min_eq_left le]
  · rw [show norm m w=m ^^^ w from min_eq_right le,relabelXor,normNot]
theorem relit (f : Fin q → Fin q) (m w : Nat) (b : Bool) :
    relabel f (lit m b w)=lit (relabel f m) b (relabel f w) := by
  cases b
  · rfl
  · exact relabelXor ..
theorem mapGate (f : Fin q → Fin q) (m a b : Nat) (p r : Bool) :
    ∃ u v, mapWord f m (word m p r a b)=word (relabel f m) u v (mapWord f m a) (mapWord f m b) := by
  obtain ⟨u,eu⟩ := litOfNorm (relabel f m) (relabel f a) p
  obtain ⟨v,ev⟩ := litOfNorm (relabel f m) (relabel f b) r
  refine ⟨u,v,?_⟩
  unfold word
  rw [mapNorm,mapWord,relabelAnd,relit,relit]
  exact congrArg _ (congrArg₂ (· &&& ·) eu.symm ev.symm)
theorem mappedLive {m g k S} (f : Fin q → Fin q) (run : live m g k S) :
    build (relabel f m) (mapWord f m g) k (S.image (mapWord f m)) := by
  induction k generalizing S with
  | zero =>
    rcases run with ⟨rfl,_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
  | succ _ ih =>
    rcases run with ⟨U,a,b,p,r,rfl,_,_,_,_,tl⟩
    obtain ⟨u,v,ev⟩ := mapGate f m a b p r
    have next := ih tl
    rw [Finset.image_insert,ev] at next
    refine Or.inr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_insert_self ..),
      _,Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)),u,v,?_⟩
    apply buildMono (Finset.insert_subset_insert _ _) next
    exact Finset.image_mono _ ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
theorem scopeMap {m g rawG cap pm pg : Nat} {pins pp : List Nat} (f : Fin q → Fin q)
    (old : ∀ {j S}, j ≤ cap → S ⊆ pins.toFinset → ¬live m rawG j S)
    (mask : relabel f pm=m) (goal : mapWord f pm (restricted pm pg)=rawG)
    (ng : rawG≠0) (good : ∀ x∈pins, Masked m x ∧ norm m x=x)
    (provide : ∀ x∈pp, mapWord f pm x∈insert 0 pins.toFinset)
    (sub : g &&& pm=pm) (pr : ¬maskedFlat pm pg) (nz : restricted pm pg≠0) :
    Scope g pg (pm,pp,cap) := by
  refine ⟨sub,pr,nz,?_⟩
  intro j S le ss v
  have b := mappedLive f v
  change build (relabel f pm) (mapWord f pm (restricted pm pg)) j (S.image (mapWord f pm)) at b
  rw [mask,goal] at b
  have lift : S.image (mapWord f pm) ⊆ insert 0 pins.toFinset := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact provide x (List.mem_toFinset.mp (ss hx))
  obtain ⟨i,ij,T,st,rn⟩ := compression ng (Finset.mem_insert_self ..) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hm
    · exact ⟨by simp [Masked],normZero _⟩
    · exact good x (List.mem_toFinset.mp hm)) (buildMono lift b)
  change j≤cap at le
  apply old (by omega : i≤cap) _ rn
  intro x xm
  exact (Finset.mem_insert.mp (st xm)).resolve_left (nonzeroOfLive rn x xm)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem restrictedNorm {M m : Nat} (sm : M &&& m=m) (x : Nat) :
    restricted m (norm M x) = restricted m x := by
  unfold norm
  rcases le_total x (M ^^^ x) with le|le
  · rw [min_eq_left le]
  · rw [min_eq_right le,restricted,cofNot sm,normNot]; rfl
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem restrictedGate {M m} (sm : M &&& m=m) (a b : Nat) (p q : Bool) :
    ∃ p' q', restricted m (word M p q a b) = word m p' q' (restricted m a) (restricted m b) := by
  obtain ⟨u,su⟩ := litOfNorm m (a &&& m) p
  obtain ⟨v,sv⟩ := litOfNorm m (b &&& m) q
  have litRestr (w : Nat) (sg : Bool) : lit M sg w &&& m=lit m sg (w &&& m) := by
    cases sg
    · rfl
    · exact cofNot sm w
  refine ⟨u,v,?_⟩
  unfold word
  rw [restrictedNorm sm,restricted,show (lit M p a &&& lit M q b) &&& m =
       (lit M p a &&& m) &&& (lit M q b &&& m) by ac_rfl,litRestr,litRestr]
  exact congrArg _ (congrArg₂ (· &&& ·) su.symm sv.symm)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem restrictedZero (m a : Nat) : restricted m a=0 ↔ maskedFlat m a := by
  unfold restricted norm maskedFlat
  rcases le_total (a &&& m) (m ^^^ (a &&& m)) with h|h
  · rw [min_eq_left h]
    exact ⟨Or.inl, fun v => v.elim id (fun e => by simpa [e] using h)⟩
  · rw [min_eq_right h]
    constructor
    · intro e
      right
      calc a &&& m = m ^^^ (m ^^^ (a &&& m)) := by simp
           _ = m := by rw [e]; simp
    · rintro (e|e)
      · simpa [e] using h
      · simp [e]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem restrictFree {M g k S} (v : live M g k S) (m) (sm : M &&& m=m) (pg : ¬maskedFlat m g) :
    ∃ n, n+(flatSet m S).card≤k ∧ build m (restricted m g) n (pool m S) := by
  induction k generalizing S with
  | zero =>
    rcases v with ⟨rfl,_⟩
    have f := not_or.mp pg
    exact ⟨0,by simp [flatSet,f.1,f.2],by simp [build,pool]⟩
  | succ k ih =>
    rcases v with ⟨U,a,b,p,q,rfl,_,_,_,fresh,tail⟩
    let z := word M p q a b
    obtain ⟨n,cap,built⟩ := ih tail
    have nu : z∉U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert z U)).card≤k at cap
    rw [flIns nu] at cap
    have ca := flLe m a (insert b U)
    have cb := flLe m b U
    obtain ⟨u,w,rec⟩ := restrictedGate sm a b p q
    by_cases sa : maskedFlat m a ∨ maskedFlat m b
    · have simple : restricted m z=0 ∨ restricted m z=restricted m a ∨ restricted m z=restricted m b := by
        rw [show restricted m z=_ from rec]
        rcases sa with fa|fb
        · rw [(restrictedZero m a).mpr fa]
          exact (zeroWord (maskedNorm (restrictWord m b)) (normIdem ..) u w).imp_right Or.inr
        · rw [(restrictedZero m b).mpr fb]
          have eq : word m u w (restricted m a) 0 = word m w u 0 (restricted m a) := by simp [word,Nat.and_comm]
          rw [eq]
          exact (zeroWord (maskedNorm (restrictWord m a)) (normIdem ..) w u).imp_right Or.inl
      have remaining : n+(flatSet m (insert a (insert b U))).card≤k+1 := by
        by_cases f : maskedFlat m a
        · by_cases h : maskedFlat m b
          · have zf : maskedFlat m z := (restrictedZero ..).mp (by
              rcases simple with hz|hz|hz
              · exact hz
              · exact hz.trans ((restrictedZero ..).mpr f)
              · exact hz.trans ((restrictedZero ..).mpr h))
            simp only [f,h,zf,ite_true] at ca cb cap
            omega
          · simp only [f,h,ite_true,ite_false] at ca cb
            omega
        · simp only [f,ite_false] at ca
          split at cb <;> omega
      refine ⟨n,remaining, buildMono ?_ built⟩
      rw [poolIns,poolIns,poolIns]
      apply Finset.insert_subset _ ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      rcases simple with hz|hz|hz
      · rw [hz]; simp [pool]
      · exact Finset.mem_insert.mpr (Or.inl hz)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hz))
    · have fa : ¬maskedFlat m a := fun h => sa (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => sa (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr ⟨restricted m a,?_,restricted m b,?_,u,w,buildMono ?_ built⟩⟩
      · rw [poolIns]; exact Finset.mem_insert_self ..
      · rw [poolIns,poolIns]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      · rw [poolIns,poolIns,poolIns,rec]
        exact Finset.insert_subset_insert _ ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
end FreeWire
namespace FreeWire.Paid
structure Fact where
  m : Nat
  pins : List Nat
  cap : Nat
  more : List Nat
def usable (m : Nat) (ps : List Nat) (z : Nat) := ps.any fun a => ps.any fun b =>
  [false,true].any fun p => [false,true].any fun q => z == word m p q a b
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem pay {m g n : Nat} (extra : List Nat) {S : Finset Nat}
    (created : ∀ w∈extra, ∃ a∈S, ∃ b∈S, ∃ p q, w=word m p q a b)
    (built : build m g n (S ∪ extra.toFinset)) : build m g (n+extra.length) S := by
  induction extra generalizing S with
  | nil => simpa using built
  | cons w tail ih =>
    obtain ⟨a,ha,b,hb,p,q,eq⟩ := created w (by simp)
    change build m g ((n+tail.length)+1) S
    refine Or.inr ⟨a,ha,b,hb,p,q,?_⟩
    rw [←eq]
    apply ih
    · intro x hx
      obtain ⟨l,hl,r,hr,p,q,v⟩ := created x (List.mem_cons_of_mem _ hx)
      exact ⟨l,Finset.mem_insert_of_mem hl,r,Finset.mem_insert_of_mem hr,p,q,v⟩
    · simpa only [List.toFinset_cons,Finset.union_insert,Finset.insert_union] using built
def extra (f : Fact) (ws : List Nat) :=
  ((ws.map (restricted f.m)).filter (fun w => w != 0 && !f.pins.contains w)).eraseDups
def closes (k : Nat) (ws : List Nat) (f : Fact) :=
  let max := f.cap+flatCount f.m ws
  decide (k≤max) && (let xs:=extra f ws; decide (k+xs.length≤max) && xs.all f.more.contains)
def Ready (m g : Nat) (f : Fact) :=
  Scope m g (f.m,f.pins,f.cap) ∧ (∀ x∈f.pins, Masked f.m x ∧ norm f.m x=x) ∧
  f.more.all (usable f.m f.pins)=true
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem closesFalse {M g j k ws f} (h : Ready M g f) (nd : ws.Nodup)
    (v : live M g j ws.toFinset) (le : j≤k) : closes k ws f=false := by
  apply Bool.eq_false_iff.mpr
  intro up
  obtain ⟨sc,clean,cheap⟩ := h
  obtain ⟨sm,pg,nz,lb⟩ := sc
  simp only [closes,Bool.and_eq_true,decide_eq_true_eq] at up
  let S := insert 0 f.pins.toFinset
  obtain ⟨n,cap,sol⟩ := restrictFree v f.m sm pg
  have support : pool f.m ws.toFinset ⊆ S ∪ (extra f ws).toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hm
    · exact Finset.mem_union_left _ (Finset.mem_insert_self ..)
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp hm
    by_cases pre : x∈S
    · exact Finset.mem_union_left _ pre
    apply Finset.mem_union_right
    apply List.mem_toFinset.mpr
    have n0 : x≠0 := fun u => pre (u ▸ Finset.mem_insert_self ..)
    have np : x∉f.pins := fun u => pre (Finset.mem_insert_of_mem (List.mem_toFinset.mpr u))
    have mem : x∈ws.map (restricted f.m) := List.mem_map.mpr ⟨a,List.mem_toFinset.mp ha,e⟩
    simpa [extra,n0,np] using mem
  have cr (w) (hw : w∈extra f ws) : ∃ a∈S, ∃ b∈S, ∃ p q, w=word f.m p q a b := by
    have mem := List.contains_iff_mem.mp (List.all_eq_true.mp up.2.2 w hw)
    have use := List.all_eq_true.mp cheap w mem
    simp only [usable,List.any_eq_true,beq_iff_eq] at use
    obtain ⟨a,ha,b,hb,p,_,q,_,e⟩ := use
    exact ⟨a,Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha),b,Finset.mem_insert_of_mem (List.mem_toFinset.mpr hb),p,q,e⟩
  obtain ⟨u,hu,T,ht,lv⟩ := compression nz (Finset.mem_insert_self ..) (S:=S) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨by simp [Masked],normZero _⟩
    · exact clean x (List.mem_toFinset.mp hx)) (pay _ cr (buildMono support sol))
  rw [←flatCountCard f.m nd] at cap
  have limit := up.2.1
  apply lb (j:=u) (by change u≤f.cap; change k+(extra f ws).length≤f.cap+flatCount f.m ws at limit; omega) _ lv
  intro x hx
  exact (Finset.mem_insert.mp (ht hx)).resolve_left (nonzeroOfLive lv x hx)
def allow (fs : List Fact) (k : Nat) (ws : List Nat) := !(fs.any (closes k ws))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem allowed {M g j k fs ws} (h : ∀ f∈fs, Ready M g f) (nd : ws.Nodup)
    (v : live M g j ws.toFinset) (le : j≤k) : allow fs k ws=true := by
  simp only [allow,Bool.not_eq_true',List.any_eq_false]
  intro a mem
  simp [closesFalse (h a mem) nd v le]
end FreeWire.Paid
namespace FreeWire.Bulk
def fact : Nat → Paid.Fact
  | 0 => ⟨101376,[3072,33792],2,[1024,2048,32768,35840]⟩
  | 1 => ⟨295200,[288,32800],2,[32,256,32768,33056]⟩
  | 2 => ⟨294921,[9,32769],2,[1,8,32768,32777]⟩
  | 3 => ⟨371723,[11264,11275,33793,101379],5,[11,1024,1025,3072,3075,8192,8200,10240,10250,32768,32769,44033,44043,67586,98304,98307,109571,109579]⟩
  | 4 => ⟨912411,[27648,27675,33793,67586,270344],5,[27,1024,1025,2048,2050,8192,8200,19456,19475,25600,25625,26624,26650,32768,32769,60417,60443,65536,65538,93186,93211,101379,262144,262152,289800,289819,304137,337930]⟩
  | 5 => ⟨10250,[10,2050],2,[2,8,2048,2058]⟩
  | 6 => ⟨12672,[384,4224],2,[128,256,4096,4480]⟩
  | 7 => ⟨14798,[448,462,2114,6342],4,[14,64,66,192,198,256,264,384,396,2048,2050,2498,2510,4228,6144,6150,6598,6606]⟩
  | 8 => ⟨426413,[13,416,32801,164005],5,[1,5,8,12,32,160,256,384,429,32769,32800,32813,33185,131204,163845,164000,164013,164261]⟩
  | 9 => ⟨10560,[320,2112],2,[64,256,2048,2368]⟩
  | 10 => ⟨15153614,[14,448,14336,458752,2164802,4329604,6494406],6,[2,4,6,8,10,12,64,128,192,256,320,384,462,2048,4096,6144,8192,10240,12288,14350,14784,65536,131072,196608,262144,327680,393216,458766,459200,473088,2099266,2162754,2164738,2164800,2164814,2165186,2177090,2558018,4198532,4325508,4329476,4329600,4329614,4329924,4339844,4657284,6297798,6488262,6494214,6494400,6494414,6494662,6502598,6756550]⟩
  | 11 => ⟨7576583,[7,7168,229376,2164738,3247107],5,[2,3,4,5,2048,3072,4096,5120,7175,65536,98304,131072,163840,229383,236544,1082369,2099202,2162690,2164736,2164743,2169858,2328578,3148803,3244035,3247104,3247111,3251203,3378179]⟩
  | 12 => ⟨14071213,[13,416,13312,425984,1082401,4329604,5412005],6,[1,4,5,8,9,12,32,128,160,256,288,384,429,1024,4096,5120,8192,9216,12288,13325,13728,32768,131072,163840,262144,294912,393216,425997,426400,439296,1049633,1081377,1082369,1082400,1082413,1082785,1094689,1475617,4198532,4325508,4329476,4329600,4329613,4329892,4338820,4624516,5248165,5406885,5411845,5412000,5412013,5412261,5420197,5674149]⟩
  | 13 => ⟨16235535,[15,15360,491520,1082369,2164738,4329476,7576583],6,[1,2,4,7,8,11,13,14,1024,2048,4096,7168,8192,11264,13312,14336,15375,32768,65536,131072,229376,262144,360448,425984,458752,491535,506880,1049601,1081345,1082368,1082383,1096705,1541121,2099202,2162690,2164736,2164751,2178050,2590722,3247107,4198404,4325380,4329472,4329487,4340740,4689924,5411845,6494214,7347207,7569415,7576576,7576591,7584775,7838727]⟩
  | 14 => ⟨16235535,[15,15360,491520,1082369,2164738,4329476],7,[1,2,4,11,13,14,1024,2048,4096,11264,13312,14336,15375,32768,65536,131072,360448,425984,458752,491535,506880,1049601,1081345,1082368,1082383,1096705,1541121,2099202,2162690,2164736,2164751,2178050,2590722,3247107,4198404,4325380,4329472,4329487,4340740,4689924,5411845,6494214]⟩
  | 15 => ⟨16235535,[15,15360,491520,1082369,4329476,7576583],7,[1,4,7,8,11,14,1024,4096,7168,8192,11264,14336,15375,32768,131072,229376,262144,360448,458752,491535,506880,1049601,1081345,1082368,1082383,1096705,1541121,3247107,4198404,4325380,4329472,4329487,4340740,4689924,5411845,6494214,7347207,7569415,7576576,7576591,7584775,7838727]⟩
  | _ => ⟨0,[],0,[]⟩
def Core (f : Paid.Fact) := (∀ x∈f.pins, Masked f.m x ∧ norm f.m x=x) ∧
  f.more.all (Paid.usable f.m f.pins)=true ∧
  ∀ {j S}, j≤f.cap → S⊆f.pins.toFinset → ¬live f.m (restricted f.m 16065763) j S
def direct (f : Paid.Fact) (i : Nat) := !unrun f.m (restricted f.m 16065763) f.cap (rootWords f.pins i)
def valid (f : Paid.Fact) := (∀ x∈f.pins, Masked f.m x ∧ norm f.m x=x) ∧ f.more.all (Paid.usable f.m f.pins)=true ∧ Masked f.m (restricted f.m 16065763) ∧ f.pins.Nodup
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
instance (f : Paid.Fact) : Decidable (valid f) := by unfold valid Masked; infer_instance
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem ofTests {f} (ready : valid f) (test : treeBlock 0 (2^f.pins.length) (direct f)=true) : Core f := by
  refine ⟨ready.1,ready.2.1,?_⟩
  apply unfloorCheck ready.2.2.1 ready.2.2.2
  intro i hi
  simpa only [direct,Bool.not_eq_true'] using treeBlock_at test (i:=i) (Nat.zero_le _) (by simpa using hi)
def fits (m g : Nat) (f : Paid.Fact) : Prop := m &&& f.m = f.m ∧ ¬maskedFlat f.m g ∧ restricted f.m g=restricted f.m 16065763 ∧ restricted f.m g≠0
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
instance (m g) (f) : Decidable (fits m g f) := by unfold fits maskedFlat; infer_instance
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem ready {m g f} (co : Core f) (ok : fits m g f) : Paid.Ready m g f := by
  refine ⟨⟨ok.1,ok.2.1,ok.2.2.2,?_⟩,co.1,co.2.1⟩
  intro j S le su
  rw [ok.2.2.1]
  exact co.2.2 le su
def directIds : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem directCore {i} (hi : i∈directIds) : Core (fact i) := by
  apply ofTests
  · simp only [directIds,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals as_aux_lemma => decide +kernel
  · simp only [directIds,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals iterate 5 (all_goals apply splitBlock)
    all_goals as_aux_lemma => decide +kernel
structure Data where
  m : Nat
  g : Nat
  cap : Nat
  pins : List Nat
  fs : List Nat
  size : Nat
  buckets : Nat
  wbase : Nat
  woff : Nat
  soff : Nat
  coff : Nat
def data : Nat → Data
  | 503 => ⟨1048544,337120,7,[992,31744,33824,67648,135296,270592],[0,1],127,31,64,0,0,0⟩
  | 510 => ⟨33553439,16065539,8,[31744,1015808,1047583,1082369,2164738,4329476,8658952],[2,3,4],149,47,32,34,31,127⟩
  | 751 => ⟨16235535,169996,7,[15,15360,491520,1082369,2164738,4329476],[5,2],139,29,32,64,78,276⟩
  | 895 => ⟨507375,170252,7,[15,480,15360,15855,33825,67650,236775],[6,7,2,8],109,29,32,94,107,415⟩
  | 959 => ⟨507375,170252,7,[15,480,15360,15855,33825,135300,236775],[0,3,9],61,11,16,118,136,524⟩
  | 1022 => ⟨507375,170252,7,[480,15360,15855,33825,67650,135300,236775],[7,0,8,2,5],89,29,32,133,147,585⟩
  | 1007 => ⟨16236015,170252,8,[15,480,15360,491520,1082401,2164802,4329604,7576807],[10,11,12,13,14,15,0,2],673,197,128,156,176,674⟩
  | _ => ⟨0,0,0,[],[],0,1,1,0,0,0⟩
def wordData0 : Array Nat := #[0,128,864,928,0x5c00,0x6c00,0x6f60,0x7b40,0x7bc0,0x7c80,0x7f60,0x7fe0,0x84a0,0x10040,0x108c0,0x10be0,0x17c40,0x20080,0x25c80,0x27bc0,0x27c80,0x27fe0,0x284a0,0x294a0,0x318c0,0x37cc0,0x42000,0x42360,0x423e0,0x47d00,0x52040,0x52940]
def wordData1 : Array Nat := #[0x63180,0x67d80,0,31,0x7800,0x7c1f,0xe8000,0xef41d,0xf781e,0xf801f,0xffc00,0x100401,0x10fc01,0x1f8401,0x210002,0x217c02,0x2f8802,0x310403,0x318c03,0x427804,0x427c04,0x4e9004,0x4f9004,0x4ffc04,0x529405,0x52fc05,0x5f9405,0x631806,0x637c06,0x6f9806,0xa5280a,0xc6300c]
def wordData2 : Array Nat := #[0,12,13,14,0x3800,0x68000,0x7bc00,0x108001,0x10840d,0x10840f,0x10b401,0x10bc01,0x10bc0d,0x200802,0x21080e,0x21080f,0x270802,0x278802,0x27880e,0x318c03,0x318c0f,0x31bc03,0x35ac03,0x378c03,0x37bc03,0x421000,0x42100f,0x529405,0x631806,0x739c07,0,224]
def wordData3 : Array Nat := #[256,271,0x421,0x5e1,0x1ce7,0x39ce,0x84e1,0x85e1,0x108e2,0x109e2,0x13c42,0x18de3,0x29405,0x294a5,0x2bca5,0x318c6,0x380e7,0x39c00,0x39c07,0x39ce0,0x39cef,0x39de7,0,0x1ce7,0x8420,0x842f,0x85e0,0x85e1,0x85ef,0x18c63,0x211e4,0x23c84]
def wordData4 : Array Nat := #[0x294a5,0x295e5,0x318c0,0x318c6,0x39ce0,0,128,224,0x2d6b,0x2deb,0x340d,0x35ad,0x3c0f,0x3de0,0x84a1,0x84e1,0x85e1,0xbc21,0xbde1,0x108c2,0x108e2,0x109e2,0x18ce3,0x18de3,0x21004,0x23c04,0x23c84,0x39c07,0,13,14,264]
def wordData5 : Array Nat := #[363,495,0x900,0x90f,0x1c00,0x1d00,0x3400,0x3800,0x380e,0x3c0f,0x3de0,0x8100,0x810f,0x29800,0x38000,0x38100,0x68000,0x6800d,0x6b800,0x70000,0x7800f,0x781e0,0x7bc00,0x10840d,0x10842d,0x10842f,0x1085a0,0x1085e1,0x1085ef,0x109c21,0x10b421,0x10bc21]
def wordData6 : Array Nat := #[0x10bde1,0x178421,0x1785e1,0x21080e,0x21084e,0x21084f,0x2109c0,0x2109e2,0x2109ef,0x213c42,0x213de2,0x238842,0x270842,0x278842,0x2789e2,0x318d63,0x318d6f,0x401084,0x4011e4,0x420084,0x421080,0x42108f,0x4211e0,0x4211e4,0x4211ef,0x421984,0x423c84,0x429184,0x479084,0x4791e4,0x528005,0x5280a0]
def wordData7 : Array Nat := #[0x5280a5,0x5281a0,0x5281a5,0x5281e0,0x5281e5,0x5291a4,0x529405,0x5294a5,0x5295a5,0x5295e5,0x6018c6,0x6019c6,0x6019e6,0x631806,0x6318c6,0x6319c6,0x6319e6,0x701ce0,0x701ce7,0x701de7,0x703ce7,0x709ce7,0x709de7,0x7100e7,0x7104e7,0x711ce2,0x711ce7,0x7380e0,0x7380e7,0x7381e7,0x7384e1,0x7384e7]
def wordData8 : Array Nat := #[0x7388e7,0x7389e7,0x739ce0,0x739cef,0x739de0,0x739de7,0x739def,0x73bce7,0x7780e7,0x779ce7]
def wordData (i : Nat) := (if i<128 then (if i<64 then (if i<32 then wordData0 else wordData1) else (if i<96 then wordData2 else wordData3)) else (if i<192 then (if i<160 then wordData4 else wordData5) else (if i<224 then wordData6 else (if i<256 then wordData7 else wordData8))))[i % 32]?.getD 0
def saltData0 : Array Nat := #[23,14,5,2,22,2,1,0,0,0,37,0,0,1,0,22,6,0,3,11,10,35,19,27,0,25,14,12,21,3,15,32]
def saltData1 : Array Nat := #[7,13,5,6,12,0,0,19,0,23,15,4,48,8,2,0,32,15,84,9,46,6,6,1,8,16,2,57,10,0,0,16]
def saltData2 : Array Nat := #[1,18,7,9,1,1,5,2,9,1,4,0,0,16,1,138,3,1,13,2,4,0,9,1,6,43,12,0,0,0,10,12]
def saltData3 : Array Nat := #[0,6,15,49,7,0,13,1,3,127,4,13,0,1,0,0,14,9,2,2,10,17,12,1,11,12,4,2,3,0,0,45]
def saltData4 : Array Nat := #[5,3,0,0,3,7,1,6,17,22,1,0,7,0,14,12,4,5,8,39,0,0,2,51,0,3,0,4,4,0,3,8]
def saltData5 : Array Nat := #[8,0,0,17,0,77,33,15,2,0,33,8,2,10,0,55,0,4,2,275,0,35,3,0,6,39,98,0,0,2,111,0]
def saltData6 : Array Nat := #[231,232,29,85,151,16,71,4,2,25,0,2,2,10,0,4,59,0,3,1,28,63,8,14,17,0,3,11,8,7,10,100]
def saltData7 : Array Nat := #[14,32,1,56,26,77,6,21,0,23,2,0,48,34,0,76,0,5,5,18,0,2,1,18,13,28,10,0,2,25,23,37]
def saltData8 : Array Nat := #[14,0,104,12,41,125,116,7,0,57,2,9,23,82,10,7,3,2,6,82,4,18,0,0,4,47,15,0,1,7,9,0]
def saltData9 : Array Nat := #[46,0,0,62,58,1,129,9,0,0,15,89,95,0,0,36,0,0,46,0,13,10,0,97,11,1,12,1,0,109,0,3]
def saltData10 : Array Nat := #[15,0,8,0,4,46,12,91,92,153,10,56,5,0,127,36,5,64,9,13,3,110,2,74,0,9,18,0,1,64,4,7]
def saltData11 : Array Nat := #[40,260,8,54,12,4,217,10,4,51,102,33,108,22,2,165,0,16,2,23,16]
def saltData (i : Nat) := (if i<192 then (if i<96 then (if i<32 then saltData0 else (if i<64 then saltData1 else saltData2)) else (if i<128 then saltData3 else (if i<160 then saltData4 else saltData5))) else (if i<288 then (if i<224 then saltData6 else (if i<256 then saltData7 else saltData8)) else (if i<320 then saltData9 else (if i<352 then saltData10 else saltData11))))[i % 32]?.getD 0
def slotData0 : Array Nat := #[0,0,0x3fe6,0x7102103,0,0x5ab5,0,0x6943454,0xaf6,0,0,0,0,0x2fd6,0,0x7974,0x1c3575,0x183e65,0x7142cc4,0x17d6,0x3f7,0,0,0,0x1f50d5,0,0xb0ae5,0x144255,0x86d5,0x1a2de5,0,0x6f6]
def slotData1 : Array Nat := #[0x1c18e4,0x7102843,0,0,0x102314,0x7100864,0x3a75,0x143655,0,0x7194c02,0x1c21a4,0x7195443,0x62f6,0x71f6,0x7101c02,0x1a50f5,0x207c75,0x6376,0x7102d44,0x7144c83,0x6995054,0x143ec5,0x1c1ca3,0x100a75,0x70d0864,0x53d6,0x1a4175,0x81f6,0x1f5255,0x2fe6,0x7143454,0x1a50d5]
def slotData2 : Array Nat := #[0x101e13,0x1af5,0x102a54,0x1c50f5,0x23b5,0x71550c4,0,0x140ec5,0x142ed5,0x1c28e4,0x194e13,0,0x195654,0,0,0x52f6,0x5fb6,0x82f6,0x26d5,0x102f55,0x195255,0x171695,0x1e5053,0x1eb4,0x144e94,0xd0a75,0x4376,0x185255,0x5ef6,0x1c2de5,0x7195054,0x52d6]
def slotData3 : Array Nat := #[0x6cf5,0x1552d5,0x206075,0x1ad5,0x1a3575,0x1c50d5,0x1c08e5,0x32b5,0x3776,0x7f76,0x2af5,0x52d5,0x46f6,0x4ad5,0x77d6,0x185e35,0x2ff6,0,0x1f6075,0x69f6,0,0,0,0x2ad5,0x7df6,0x13d6,0x1c4175,0x205cb5,0,0,0xfe6,0x1c72d6]
def slotData4 : Array Nat := #[0x1564e5,0x143d96,0x2502c25,0x144d56,0xe3f7,0x24c1ca5,0x17e7,0x121da6,0x7e75,0xd4e76,0x1fb7,0x1cc8f6,0x3143d15,0x39270c5,0x102e36,0x1245c6,0x47f7,0x126ce6,0x6ef7,0x18a556,0xfb6,0x1455c6,0x163536,0xddd6,0x127c64,0xade6,0,0x1245e6,0x1ca1d6,0x173525,0x95f7,0x1683f05]
def slotData5 : Array Nat := #[0,0x3521ca5,0x15a5d6,0,0,0x124d76,0,0xc5e76,0x5f77,0x143db6,0x24c5c65,0x125d66,0,0,0x1415c6,0xe2e96,0x2fb7,0x2902c15,0x1894645,0x128566,0xb3f36,0x1a81e85,0x94756,0x1445c6,0x1445d6,0x122da6,0x146cd6,0x8de6,0x57e7,0x147c54,0,0x3525c65]
def slotData6 : Array Nat := #[0x28d4c55,0xbde6,0x66f7,0x2b464c5,0x157c43,0x81f96,0x198476,0x83fa6,0xd1eb6,0x24e2c85,0xadd6,0x47e7,0x15a5c6,0x1cd8d5,0x1235a6,0x3146c55,0x9dd6,0x154d55,0x146cf6,0x2481d85,0x192cb6,0xedf7,0,0xc4e76,0,0x1264e6,0x93f36,0x95e7,0x148556,0x39228a5,0xadf6,0x4f77]
def slotData7 : Array Nat := #[0x1ab4645,0x7f8,0x24c4c65,0x37b7,0xb4756,0x124d66,0x142d96,0xc46e6,0x1c2ab6,0xa3726,0x83f86,0xb5f7,0x2883d85,0x1595c6,0x77d7,0x143596,0xd5e76,0x1275c6,0x3fb7,0,0x1464d6,0x2b24d45,0x3524c65,0,0x1a94e6,0x145d56,0,0x27d7,0x121db6,0xcdf7,0x2893d15,0]
def slotData8 : Array Nat := #[0x1225c6,0x28c4c55,0x1464f6,0x8777,0x28a3505,0x1b2c95,0,0xa5d7,0x81f86,0xc1eb6,0x3942895,0x47d7,0x1c91e6,0x125d76,0x2ac4c44,0xf4644,0xa5f7,0x1595e6,0x3146455,0xd46e6,0xdcd75,0x9a765,0x71f6,0xdcc75,0x117ae04,0x53e5,0x8bea5,0x9a665,0x4f76,0x3be5,0,0x89295]
def slotData9 : Array Nat := #[0x17b6,0x46b6,0x47b6,0x2f76,0xdc5b5,0x8a6a5,0x8a7a5,0x8ae95,0x8af95,0xd44b5,0x59715,0xdc4b5,0x94223,0x8af15,0x62a43,0x115a604,0x8ae15,0,0x46b5,0x4ef6,0,0,0x8ae14,0,0xcc4b5,0x5ab55,0xd89e5,0xe25e5,0x69f6,0xe2dd5,0x58bc5,0x4ff6]
def slotData10 : Array Nat := #[0x158ae14,0x88ea5,0x8ae35,0xd2d55,0x36f6,0x1158f04,0x9af55,0x88fa5,0x198ac14,0x6ae55,0xdc635,0xe2d55,0,0x8a2a4,0,0x1162e03,0x1bb6,0x1158e04,0x72f44,0,0x3fe6,0xdbde5,0,0x7af45,0x13d6,0x7afc5,0,0,0x3f7,0x88aa5,0x1158a04,0x1180e24]
def slotData11 : Array Nat := #[0x23e5,0x6df6,0x72f6,0x1b888a4,0x1b9c434,0x27e6,0xe0de5,0x2fd6,0xe6c75,0x5a745,0x75f5,0x58744,0x168ac13,0x7e5,0x2f56,0x1caac54,0,0x1c58d44,0xe2e55,0x946a4,0xbc6b5,0x8ae55,0x8c2b5,0x178ae14,0x1f76,0x65f6,0xcad55,0xaaf55,0xb50a44,0x128ae03,0x2f55,0x6f76]
def slotData12 : Array Nat := #[0x46f6,0x1bbc434,0xfe6,0x58f45,0xe4cf5,0x1bd6,0x1c9a464,0,0x1c9ac54,0xbe6,0,0,0x1158a84,0x1a8ac14,0x886a4,0x62f44,0xe4c75,0x9c6b5,0,0x1158603,0x138ae14,0x188ae14,0x9be65,0x89e35,0x1b9bc64,0x58b45,0,0,0,0,0x9bee5,0x1fc5]
def slotData13 : Array Nat := #[0,0xafc6,0,0x165dc5,0,0xabc6,0x15a3c5,0x2ac3824,0x1565a5,0,0x46c5,0xd4c95,0,0xb7e6,0x7de6,0xabe6,0x2b33a44,0,0,0,0x75c5,0,0x65b6,0x7dd6,0x2ac0984,0x1178d5,0x4eb6,0x4ec6,0x5db6,0x8ed6,0x143e55,0x7b7]
def slotData14 : Array Nat := #[0xa7c6,0x164ac5,0x85a5,0xb4cc5,0x70e55,0xb3c55,0xfc6,0x5dc6,0,0x3776,0x1659c5,0,0x1561a5,0x4ee6,0,0xd5cc5,0,0x159bc5,0x2cb2044,0x153e65,0x162265,0x566c3803,0x97b6,0,0x5de6,0x4ed6,0xfd6,0,0,0x7d7,0x1870c14,0xb3e6]
def slotData15 : Array Nat := #[0,0x3e76,0xa7d6,0x93615,0x123335,0xb2455,0x28c3c14,0x162a44,0x1e93014,0x5dd6,0,0x2a70a44,0x2676,0x2b36184,0x7f7,0x1178b5,0xf4c95,0x17d6,0xc3c35,0x179395,0xc0d95,0xbfd6,0x8eb6,0x2e55,0x173355,0x7e7,0x153a65,0x7db6,0xf3135,0xafe6,0xd4cc5,0x150bc5]
def slotData16 : Array Nat := #[0x3736,0x2ac3c24,0xc4c95,0x55870803,0xf4cc5,0x104c84,0,0x55c5,0xb4c95,0x4e96,0x164ec5,0x146595,0x6d075,0,0,0x28a55,0x2e96,0x7d7,0,0,0x638c4,0,0x1ea6,0,0,0x2ed6,0x26c5,0x18a25,0x6ed6,0x4dd6,0xb36,0x1ee6]
def slotData17 : Array Nat := #[0x6b76,0,0,0x739c5,0x18a65,0x49cc5,0,0xb76,0x7b7,0x494a5,0x6c935,0x777,0,0,0,0,0x4d36,0x7f7,0,0,0x4db6,0x40955,0x6b8d5,0x328a04,0x45d6,0x4d76,0x32e85,0x66c5,0x1ec6,0x5576,0x39cc5,0x4ac95]
def slotData18 : Array Nat := #[0x16e6,0,0,0x28a15,0x3dd6,0x5a8814,0x77c6,0x4a484,0x5ac95,0x2565,0x5d76,0x101c65,0x4d65,0x5e66,0x3f66,0x1ac3204,0xa4e5,0x6f7,0x16acc5,0x86e6,0x8ce5,0,0x105c65,0x777,0x45d6,0x9d66,0x6756,0,0,0xadd6,0xacf6,0xb766]
def slotData19 : Array Nat := #[0x9de6,0,0x128465,0xde6,0x136545,0,0xd5d45,0x5f7,0xc3615,0x155c65,0x5565,0xc1d15,0x6356,0x26c3404,0x8666,0x1334a5,0x161d25,0x1d76,0x15a4c5,0x166345,0x9ce6,0x1862a04,0x84f6,0x3f7,0x153495,0x36b6,0,0xb6e6,0x62aa5,0xc3215,0x1db6,0x84e6]
def slotData20 : Array Nat := #[0xb5e6,0x7ce5,0,0x16a9c5,0xb3e6,0x2cc3204,0xa5c5,0x32b6,0xb4545,0x5d66,0x2cc1904,0x2d53084,0x2525,0x155d45,0xc2504,0x74e5,0xacd6,0x1619a5,0x5f66,0x125c65,0xd6345,0x8d65,0x7f7,0x143484,0x25a5,0x101ca5,0xa4c5,0x46e6,0x1d36,0x1632a5,0x41d25,0x15e6]
def slotData21 : Array Nat := #[0x101c25,0x155c45,0x30284a5,0x29de7,0x186da9403,0x1ad49f4c5,0x2b31576,0x1592d56,0x38bf7,0x187029485,0x31bba95,0x7cd18a05,0xa08d36,0x1def7,0x2b08736,0x30026a6,0x1185e96,0x301f6d6,0x192c945,0x1fad7,0x303b3d6,0x34e63d6,0x5fd7,0x14d77,0x30295e6,0x18159dc85,0x181629585,0x37d6,0x2f3b955,0x11a2cb6,0x18be7,0x30352b6]
def slotData22 : Array Nat := #[0x5ed7,0xcae6,0x33057c6,0x3036295,0x3012736,0xa85945,0x252b9d6,0x19aa85345,0x3455355,0x1a7014515,0x70ca85,0x303d194,0x87b7,0x359f6d6,0x182b2b515,0x607f7,0x3019696,0x39bf7,0x30db614,0x34b1556,0x63eb6,0x181da9095,0x166b3b255,0x2cd6676,0x1de7,0x2b0a576,0x17ef7,0x349d6c6,0x15eb1d645,0xa4f88c85,0x15a3cd6,0x36b1576]
def slotData23 : Array Nat := #[0x34a5ad6,0x369d6e6,0x3009395,0x1598a3435,0x161dcc5,0x35bf7,0x18162b985,0xbf8,0xd18b26,0x182b2b115,0x3bed7,0x1d8ba96,0x6b7f7,0x182a2b195,0x3057315,0xec90ba15,0x1594a0444,0x18b0c76,0x12777,0x1598956,0x2c1f655,0x57756,0x1a6b0b615,0xcab6,0x685b86,0x18162b485,0x34ad9d6,0x35a95e6,0xe8ace6,0x60fb7,0x2b20655,0x15159d8c5]
def slotData24 : Array Nat := #[0x192cc45,0x18a3c76,0xff8,0x30294b6,0x1814a34a5,0x1da3e96,0x58776,0x15a58d6,0x182946094,0x1d88b96,0x68bd6,0x181629485,0x158d9c6,0x30294e6,0x159a956,0xa4f92c45,0x302f535,0x2b0f655,0x33393e6,0x181da3295,0x34b43c5,0x1a7029585,0x3356376,0xc05b46,0x33603b6,0x29ce7,0xed49d8c5,0x359d6e6,0x1492d66,0x302c595,0x8fb7,0xf88e96]
def slotData25 : Array Nat := #[0x90be36,0x15901f645,0x303b2d6,0x18212c484,0xf88a96,0x30236b6,0x2b23676,0x1823a9484,0x202b8d6,0x1a58a3415,0x15959dc45,0x23eb7,0x1b58a3435,0x1220a85,0x349dec6,0x606f7,0x3bad7,0x15949f4c5,0x18159d495,0x1d97ad6,0x60bf7,0x35bb3d6,0x189fcd6,0x1a7044195,0x1aa98e6,0x1d92b56,0x1883555,0x1db19d6,0x8bb7,0x158dc96,0x182a2b095,0x151dcc5]
def slotData26 : Array Nat := #[0x148bca6,0x1d91813,0x335d175,0x12f77,0x159bcc5,0x180e85685,0x34d6756,0x35a36b6,0x158e85645,0x121fa96,0x158d996,0x26ad6,0x18192b415,0x1488da6,0x1822a9484,0x149fcd6,0x685e86,0x34d7756,0x6a7d6,0x11c34,0xf92a56,0x1d82ac6,0x158dcc6,0x159dcc6,0x2b1f6d6,0x1a7194414,0x1a4a0bc15,0x34b1d56,0x18159d4c5,0x1192636,0x2b3b3d6,0x1da9cc6]
def slotData27 : Array Nat := #[0x34663d6,0x2ee7,0x302b596,0x1a6f0b414,0x333b3d6,0x34e0396,0x2b295e6,0x908736,0x2b13355,0x33ab1d6,0x1820290a5,0xadf7,0x31df7,0x2c3b355,0x29df7,0x182b1d625,0x1499cc6,0x181597495,0x182a42094,0x57b56,0x159d9d645,0xe836c5,0x5cc34,0x567f7,0,0x2c23635,0x34b83d6,0x1a6b4e255,0xf92e56,0x1ad59d4c5,0x18252c184,0x331f2d6]
def slotData28 : Array Nat := #[0x3041295,0x162bdc6,0x2e3b813,0x1b549f4c5,0x162b9c6,0x19bd7,0x335f3b6,0,0x1a58a3c15,0,0x139fcc5,0x1d8a9d6,0,0x182948094,0x15901fa45,0x2f576,0x667f7,0x28ce6,0x1497ce6,0x36ad6,0x34e0796,0x1629dc6,0x302c495,0x19ed7,0,0x3ebf7,0x2a2b9d6,0x36a95e6,0,0xacd0d905,0xc5183414,0x3305bc6]
def slotData29 : Array Nat := #[0x1d96814,0x34a95c6,0xc95945,0x33b83e6,0,0x35af7,0x30d7715,0x2025a76,0x16c35,0x36bb3d6,0x182329484,0x18a1435,0xf95855,0x369f6d6,0xebd7,0x18a3cb6,0x302bd96,0,0xace88c85,0x1da98d6,0x34bc5,0x302b996,0x2b2b956,0x162bcc6,0x3025ab6,0x2bd6756,0x2b25a76,0x37bf7,0x19b105284,0,0xc15949f404,0x3494d56]
def slotData30 : Array Nat := #[0xf8acd6,0x1192e36,0x14a0cc5,0xacc0d905,0x2b2bd56,0x15976,0x302d9b6,0x14a3cb6,0x12b77,0,0x348be96,0x3046995,0x15a89f255,0x1da99d6,0x34de555,0x4bd6,0x3046695,0x182b29525,0x2b236b6,0x29cf7,0,0x148ecc6,0xace92c45,0x3031d36,0x34b53d6,0x159a996,0x14a3ce6,0x3462294,0x2cdd6,0,0x34a9dc6,0x3355376]
def slotData31 : Array Nat := #[0x56bf7,0x182b1f615,0x1da3ad6,0x66bf7,0x20ed6,0x31ab495,0x2fd76,0x182b3b315,0x3cbd6,0x40bf7,0xf98a56,0x192b956,0x101fec6,0x181592515,0x362b595,0x30402b6,0x15a84b054,0x2b1de66,0x17a3435,0x302b496,0x301dea6,0x23ef7,0x2b1c465,0x181582485,0x158bc96,0x18a1c35,0x6d7f7,0x3056736,0x181485585,0xc98b46,0,0x181aab095]
def slotData32 : Array Nat := #[0x30d6315,0,0x182b1f215,0x2b1d666,0x1c05bc6,0,0x15a7cb054,0x1885d56,0x158e88625,0x2a2b8d6,0xf8da96,0x34b93d6,0,0,0,0x101fac6,0x15959d4c5,0x2f1d465,0,0,0x3488796,0x15989c6,0x3631535,0xef8,0x25ef7,0x3056336,0x34a3696,0x192bc56,0x2b21635,0x159dcd6,0x2b10644,0x36a36b6]
def slotData33 : Array Nat := #[0x3005796,0x34e3695,0x605a85,0xf8dac6,0x187052295,0x15901d645,0x197014414,0xf9aa56,0x18b77,0xd19b16,0xc0ed49d084,0x32e0595,0x15a69f255,0x20298e6,0x1821a94a5,0x169f8d6,0x30a9585,0x1db1d56,0x2bdd7,0,0xaced49d044,0x1f2d9b6,0x2ddf7,0x181da9585,0x3006595,0x17a3c35,0x1d9dec6,0x25af7,0x15949d465,0xd0eb16,0x18212b495,0x34d6356]
def slotData34 : Array Nat := #[0x189dc76,0x181d94915,0x15a8a0244,0x1597cd6,0,0x34e03d6,0xdbe7,0x2d9f7,0x2b3b756,0xeed7,0x2b05756,0x14835c5,0x252c9c5,0x697d7,0x1ab77,0x1b559d4c5,0x181d9d295,0x35ab5d6,0x3014d36,0x3492756,0x2b9d7,0x40af7,0x1d8da96,0x61796,0x18149d4a5,0x1829c4094,0,0xacd18905,0x159d9d255,0x2b50a55,0,0x2b4fa55]
def slotData35 : Array Nat := #[0x1629cc6,0x158c895,0x301d6b6,0x2b1f656,0x31d77,0x2b1d676,0x34e1796,0x2b3b356,0x159485545,0xc381494404,0x158f81445,0x3048995,0xdbb7,0x3053295,0x2bd6b56,0x19ae85144,0x33bb3d6,0x159d81145,0x34a3e96,0x3031576,0x30295a6,0x158e8a465,0x41ad6,0x1d8dac6,0x677f7,0x159d8ba15,0x187014615,0x1814974a5,0x2d56655,0x181d97295,0x181485485,0x1888536]
def slotData36 : Array Nat := #[0xe85ec6,0xe94c66,0x302b5d6,0x15989d465,0xc5185c15,0xed8a3c15,0x56777,0xf958c5,0xdee7,0x15949fc45,0x1dee7,0x70de86,0x34dc413,0x70db86,0x3005696,0x1183695,0xdeb7,0x301d6e6,0x3abd6,0x7cc0da05,0x1821ac484,0x69bd7,0x1815a3495,0x18149fc85,0x339f2d6,0x18252b195,0x289fad6,0xc15959d404,0x32e0695,0x2b0be36,0x607b7,0xeca0b815]
def slotData37 : Array Nat := #[0x2bcd7,0x35b1576,0x34be3d6,0x302b4d6,0x216b6,0x303b396,0x345d154,0x30176b6,0x2b05b56,0x69fd7,0x30e0796,0x1588996,0x34b33d6,0x1a6b25255,0x2ccd6,0x1a7025295,0x2b2d976,0x303b796,0x33bd6,0x2b1fe56,0x7cd0da05,0x663f7,0x2b3bb56,0x3005b96,0x18161d484,0x3456355,0x1a702d195,0xf94c56,0x673f7,0xf98ac6,0x303b696,0x159d88315]
def slotData38 : Array Nat := #[0x34b73d6,0x1cce6,0x158f88615,0x2b9d645,0xc0db26,0x187029585,0x2c1d665,0x333c3c5,0x1582cc6,0x158c8c5,0x61b96,0x2e9d6,0x1888d36,0x56f77,0x1aab8d6,0x159e6,0xd0db26,0x2b1fa56,0x18192c404,0x1818a3435,0x2f3b155,0x1485dc6,0xf9aa96,0x1a6b2d155,0x34c03d6,0x15a74c054,0x149ecc5,0x18dd94814,0x1588d96,0x2f1f455,0x187029685,0x30e0b96]
def slotData39 : Array Nat := #[0x1d94956,0x30449b6,0x19702b495,0x1592956,0x30e0696,0xe88ea6,0x13549f8c5,0x179d8b814,0x3460395,0x2b01566,0x3029da6,0x181da9485,0x301fe96,0x21eb6,0x606b7,0x18a3c36,0x34d63d6,0x2f0bc35,0x56b77,0x36295a5,0x1ad8a3435,0x30294a6,0x18202b095,0x33622b5,0x181492525,0x363b395,0xa0bc36,0x5e576,0x31bb295,0x1a6b1d645,0x181aa90a5,0x3194c35]
def slotData40 : Array Nat := #[0x19af85385,0x2b29d66,0x2b4ea76,0x15949f455,0x181d82285,0x31a94a5,0x159da9155,0x101dec6,0xe92e66,0x15989f455,0x60bb7,0x345f395,0x1abb7,0x636b6,0x32db413,0x3496c14,0x5bd7,0x1da9dc6,0x159d8a155,0x189dce6,0x3bfd7,0x303bb96,0x6c7b6,0x1824a9083,0x18162b585,0x33053c6,0x2b2b5d6,0x269fad6,0x181d92315,0x19303b195,0x35383c5,0x30315b6]
def slotData41 : Array Nat := #[0x303b296,0x687d6,0x1d9dad6,0,0x18149f4c5,0x332b1d6,0,0,0x149dce6,0x2b23e36,0x36ab5d6,0x34a56d6,0x149fcc6,0xbeb7,0x32605b6,0x1fed7,0x301fa96,0x158f8a455,0x159db1155,0x28a0ac5,0x2b29576,0x3007584,0x2b3f254,0xeca08915,0x30295b6,0x3bbd7,0xf81cc6,0x34ad5d6,0x1485cc6,0x2b1d6e6,0x1d819c6,0x181da9195]
def slotData42 : Array Nat := #[0x53ad6,0x5ed76,0x181499485]
def slotData (i : Nat) := (if i<672 then (if i<320 then (if i<160 then (if i<64 then (if i<32 then slotData0 else slotData1) else (if i<96 then slotData2 else (if i<128 then slotData3 else slotData4))) else (if i<224 then (if i<192 then slotData5 else slotData6) else (if i<256 then slotData7 else (if i<288 then slotData8 else slotData9)))) else (if i<480 then (if i<384 then (if i<352 then slotData10 else slotData11) else (if i<416 then slotData12 else (if i<448 then slotData13 else slotData14))) else (if i<576 then (if i<512 then slotData15 else (if i<544 then slotData16 else slotData17)) else (if i<608 then slotData18 else (if i<640 then slotData19 else slotData20))))) else (if i<1024 then (if i<832 then (if i<736 then (if i<704 then slotData21 else slotData22) else (if i<768 then slotData23 else (if i<800 then slotData24 else slotData25))) else (if i<928 then (if i<864 then slotData26 else (if i<896 then slotData27 else slotData28)) else (if i<960 then slotData29 else (if i<992 then slotData30 else slotData31)))) else (if i<1184 then (if i<1088 then (if i<1056 then slotData32 else slotData33) else (if i<1120 then slotData34 else (if i<1152 then slotData35 else slotData36))) else (if i<1280 then (if i<1216 then slotData37 else (if i<1248 then slotData38 else slotData39)) else (if i<1312 then slotData40 else (if i<1344 then slotData41 else slotData42))))))[i % 32]?.getD 0
def unfoldWords (d : Data) : Nat → Nat → List Nat
  | 0,_ => []
  | j+1,x => if x=0 then [] else wordData (d.woff+x%d.wbase) :: unfoldWords d j (x/d.wbase)
def bank (d : Data) (i : Nat) : Cache :=
  let x := slotData (d.coff+i)
  let m := 2^d.pins.length
  (x % 16,rootWords d.pins (x/16%m) ++ unfoldWords d 8 (x/(16*m)))
def slot (d : Data) (k : Nat) (ws : List Nat) := let h:=Mono.memoHash k ws; (h/d.buckets+saltData (d.soff+h%d.buckets))%d.size
def filter (d : Data) (k : Nat) (ws : List Nat) := polarOK d.m d.g k ws && Paid.allow (d.fs.map fact) k ws
def testN (i j : Nat) := let d:=data i; cOne (filter d) d.m d.g (fun k ws => bank d (slot d k ws)) (bank d j)
def testR (i j : Nat) := let d:=data i; cPass (filter d) d.m d.g d.cap (fun k ws => bank d (slot d k ws)) (rootWords d.pins j)
def shape (d : Data) := Masked d.m d.g ∧ d.pins.Nodup ∧ 0<d.size ∧ ∀ a∈d.fs, fits d.m d.g (fact a)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
instance (d : Data) : Decidable (shape d) := by unfold shape Masked; infer_instance
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem close {i} (cores : ∀ a∈(data i).fs,Core (fact a)) (sh : shape (data i))
    (nodes : treeBlock 0 (data i).size (testN i)=true)
    (roots : treeBlock 0 (2^(data i).pins.length) (testR i)=true) :
    ∀ {j S}, j≤(data i).cap → S⊆(data i).pins.toFinset → ¬live (data i).m (data i).g j S := by
  intro u S limit sub
  let d:=data i
  refine cRoots (filter:=filter d) (N:=d.size) (bank:=bank d) (place:=slot d) ?_ sh.1 sh.2.1 ?_ ?_ ?_ limit sub
  · intro j k ws nd le live
    apply Bool.and_eq_true_iff.mpr
    refine ⟨polarLive sh.1 nd live le,Paid.allowed ?_ nd live le⟩
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact ready (cores a ha) (sh.2.2.2 a ha)
  · exact fun _ _ => Nat.mod_lt _ sh.2.2.1
  · exact fun j hj => treeBlock_at nodes (i:=j) (Nat.zero_le _) (by simpa using hj)
  · exact fun j hj => treeBlock_at roots (i:=j) (Nat.zero_le _) (by simpa using hj)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem N503 : treeBlock 0 127 (testN 503)=true := by
  iterate 5 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem R503 : treeBlock 0 64 (testR 503)=true := by
  iterate 4 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem N510 : treeBlock 0 149 (testN 510)=true := by
  iterate 6 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem R510 : treeBlock 0 128 (testR 510)=true := by
  iterate 5 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem N751 : treeBlock 0 139 (testN 751)=true := by
  iterate 6 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem R751 : treeBlock 0 64 (testR 751)=true := by
  iterate 4 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem N895 : treeBlock 0 109 (testN 895)=true := by
  iterate 5 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem R895 : treeBlock 0 128 (testR 895)=true := by
  iterate 5 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem N959 : treeBlock 0 61 (testN 959)=true := by
  iterate 4 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem R959 : treeBlock 0 128 (testR 959)=true := by
  iterate 5 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem N1022 : treeBlock 0 89 (testN 1022)=true := by
  iterate 5 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem R1022 : treeBlock 0 128 (testR 1022)=true := by
  iterate 5 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem N1007 : treeBlock 0 673 (testN 1007)=true := by
  iterate 8 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem R1007 : treeBlock 0 256 (testR 1007)=true := by
  iterate 6 (all_goals apply splitBlock)
  all_goals as_aux_lemma => decide +kernel
end FreeWire.Bulk
namespace FreeWire
def G2W503R : List Nat := [992,31744,33824,67648,135296,270592]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem G2W503Floor : ∀ {j S}, j≤7 → S⊆G2W503R.toFinset → ¬live 1048544 (restricted 1048544 16065763) j S := by
  intro j S le sub
  refine Bulk.close (i:=503) ?_ (by decide +kernel) Bulk.N503 Bulk.R503 le sub
  exact fun a ha => Bulk.directCore ((by decide +kernel : ∀ a∈(Bulk.data 503).fs, a∈Bulk.directIds) a ha)
def G2W510R : List Nat := [31744,1015808,1047583,1082369,2164738,4329476,8658952]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem G2W510Floor : ∀ {j S}, j≤8 → S⊆G2W510R.toFinset → ¬live 33553439 (restricted 33553439 16065763) j S := by
  intro j S le sub
  refine Bulk.close (i:=510) ?_ (by decide +kernel) Bulk.N510 Bulk.R510 le sub
  exact fun a ha => Bulk.directCore ((by decide +kernel : ∀ a∈(Bulk.data 510).fs, a∈Bulk.directIds) a ha)
def G2W751R : List Nat := [15,15360,491520,1082369,2164738,4329476]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem G2W751Floor : ∀ {j S}, j≤7 → S⊆G2W751R.toFinset → ¬live 16235535 (restricted 16235535 16065763) j S := by
  intro j S le sub
  refine Bulk.close (i:=751) ?_ (by decide +kernel) Bulk.N751 Bulk.R751 le sub
  exact fun a ha => Bulk.directCore ((by decide +kernel : ∀ a∈(Bulk.data 751).fs, a∈Bulk.directIds) a ha)
def G2W895R : List Nat := [15,480,15360,15855,33825,67650,236775]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem G2W895Floor : ∀ {j S}, j≤7 → S⊆G2W895R.toFinset → ¬live 507375 (restricted 507375 16065763) j S := by
  intro j S le sub
  refine Bulk.close (i:=895) ?_ (by decide +kernel) Bulk.N895 Bulk.R895 le sub
  exact fun a ha => Bulk.directCore ((by decide +kernel : ∀ a∈(Bulk.data 895).fs, a∈Bulk.directIds) a ha)
def G2W959R : List Nat := [15,480,15360,15855,33825,135300,236775]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem G2W959Floor : ∀ {j S}, j≤7 → S⊆G2W959R.toFinset → ¬live 507375 (restricted 507375 16065763) j S := by
  intro j S le sub
  refine Bulk.close (i:=959) ?_ (by decide +kernel) Bulk.N959 Bulk.R959 le sub
  exact fun a ha => Bulk.directCore ((by decide +kernel : ∀ a∈(Bulk.data 959).fs, a∈Bulk.directIds) a ha)
def G2W1022R : List Nat := [480,15360,15855,33825,67650,135300,236775]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem G2W1022Floor : ∀ {j S}, j≤7 → S⊆G2W1022R.toFinset → ¬live 507375 (restricted 507375 16065763) j S := by
  intro j S le sub
  refine Bulk.close (i:=1022) ?_ (by decide +kernel) Bulk.N1022 Bulk.R1022 le sub
  exact fun a ha => Bulk.directCore ((by decide +kernel : ∀ a∈(Bulk.data 1022).fs, a∈Bulk.directIds) a ha)
def choosePoint (v : List Nat) (i : Fin 25) : Fin 25 := Fin.ofNat 25 (v.getD i.val 0)
def G2W943R : List Nat := [15, 15360, 491520, 1082369, 4329476, 7576583]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem G2W943Floor : ∀ {j S}, j≤7 → S⊆G2W943R.toFinset → ¬live 16235535 (restricted 16235535 16065763) j S := by
  have a : Scope 33554431 16065763 (16235535,G2W943R,7) := by
    apply scopeMap (choosePoint [10, 13, 12, 11, 4, 4, 4, 4, 4, 4, 0, 3, 2, 1, 4, 15, 18, 17, 16, 4, 20, 23, 22, 21, 4]) @G2W751Floor <;> first | decide +kernel | unfold Masked; decide +kernel
  intro j S hj hs; exact a.2.2.2 hj hs
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem core14 : Bulk.Core (Bulk.fact 14) := ⟨by unfold Masked; decide +kernel, by decide +kernel, @G2W751Floor⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem core15 : Bulk.Core (Bulk.fact 15) := ⟨by unfold Masked; decide +kernel, by decide +kernel, @G2W943Floor⟩
def G2W1007R : List Nat := [15,480,15360,491520,1082401,2164802,4329604,7576807]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem G2W1007Floor : ∀ {j S}, j≤8 → S⊆G2W1007R.toFinset → ¬live 16236015 (restricted 16236015 16065763) j S := by
  intro j S le sub
  refine Bulk.close (i:=1007) ?_ (by decide +kernel) Bulk.N1007 Bulk.R1007 le sub
  intro a ha
  have split : ∀ a∈(Bulk.data 1007).fs, a∈Bulk.directIds ∨ a∈([14,15] : List Nat) := by decide +kernel
  rcases split a ha with ha|oth
  · exact Bulk.directCore ha
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at oth
    rcases oth with rfl|rfl
    · exact core14
    · exact core15
def G2W879R : List Nat := [15, 480, 15360, 491520, 1082401, 2164802, 7576807]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem G2W879Floor : ∀ {j S}, j≤8 → S⊆G2W879R.toFinset → ¬live 16236015 (restricted 16236015 16065763) j S := by
  have a : Scope 33554431 16065763 (16236015,G2W879R,8) := by
    apply scopeMap (choosePoint [0, 1, 2, 3, 4, 5, 6, 7, 8, 4, 10, 11, 12, 13, 4, 15, 16, 17, 18, 4, 20, 21, 22, 23, 4]) @G2W1007Floor <;> first | decide +kernel | unfold Masked; decide +kernel
  intro j S hj hs; exact a.2.2.2 hj hs
def G2W894R : List Nat := [480, 15360, 15855, 33825, 67650, 236775]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem G2W894Floor : ∀ {j S}, j≤7 → S⊆G2W894R.toFinset → ¬live 507375 (restricted 507375 16065763) j S := by
  have a : Scope 33554431 16065763 (507375,G2W894R,7) := by
    apply scopeMap (choosePoint [0, 1, 2, 3, 4, 5, 6, 7, 8, 4, 10, 11, 12, 13, 4, 15, 16, 17, 18, 4, 4, 4, 4, 4, 4]) @G2W895Floor <;> first | decide +kernel | unfold Masked; decide +kernel
  intro j S hj hs; exact a.2.2.2 hj hs
def lightTwo : Nat → Nat × Nat × List Nat
  | 509 => (1048544,7,[31744, 32736, 33824, 67648, 135296, 270592])
  | 759 => (371723,5,[11, 11264, 33793, 67586])
  | 765 => (439712,5,[13312, 13728, 33824, 135296])
  | 766 => (14798,5,[448, 462, 2114, 4228])
  | 767 => (507360,6,[480, 15360, 15840, 33824, 67648, 135296])
  | 887 => (426413,5,[13, 416, 32801, 164005])
  | 893 => (439725,6,[13, 13312, 13741, 33825, 169125])
  | 951 => (371723,5,[11, 11264, 33793, 101379])
  | 955 => (473550,6,[14, 448, 14798, 135300, 202950])
  | 957 => (372064,5,[11264, 11616, 33824, 101472])
  | 958 => (371723,5,[11264, 11275, 33793, 101379])
  | 1015 => (439725,6,[13, 416, 13312, 33825, 135300, 169125])
  | 1021 => (439725,6,[13, 13312, 13741, 33825, 135300, 169125])
  | _ => (0,0,[])
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem lightTwoDone {i k : Nat} (hi : i∈([509, 759, 765, 766, 767, 887, 893, 951, 955, 957, 958, 1015, 1021] : List Nat)) (cap : k≤11) : ¬LiveWord 33554431 16065763 k 2 (rootWords full123883Raw i).toFinset := by
  apply smallApply (m:=(lightTwo i).1) (cap:=(lightTwo i).2.1) (rs:=(lightTwo i).2.2) _ _ cap
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals as_aux_lemma => decide +kernel
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals iterate 4 (all_goals apply splitBlock)
    all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem twoSlim {i k : Nat} (hi : i∈twoSeeds) (cap : k≤11) : ¬LiveWord 33554431 16065763 k 2 (rootWords full123883Raw i).toFinset := by
  by_cases li : i∈([509, 759, 765, 766, 767, 887, 893, 951, 955, 957, 958, 1015, 1021] : List Nat)
  · exact lightTwoDone li cap
  have pick : ∀ j∈twoSeeds, j∉([509, 759, 765, 766, 767, 887, 893, 951, 955, 957, 958, 1015, 1021] : List Nat) → j∈([503, 510, 751, 879, 894, 895, 943, 959, 1007, 1022] : List Nat) := by decide +kernel
  have hb := pick _ hi li
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact closeToken 2 503 1048544 7 G2W503R (by unfold maskedFlat; decide +kernel) @G2W503Floor cap
  · exact closeToken 2 510 33553439 8 G2W510R (by unfold maskedFlat; decide +kernel) @G2W510Floor cap
  · exact closeToken 2 751 16235535 7 G2W751R (by unfold maskedFlat; decide +kernel) @G2W751Floor cap
  · exact closeToken 2 879 16236015 8 G2W879R (by unfold maskedFlat; decide +kernel) @G2W879Floor cap
  · exact closeToken 2 894 507375 7 G2W894R (by unfold maskedFlat; decide +kernel) @G2W894Floor cap
  · exact closeToken 2 895 507375 7 G2W895R (by unfold maskedFlat; decide +kernel) @G2W895Floor cap
  · exact closeToken 2 943 16235535 7 G2W943R (by unfold maskedFlat; decide +kernel) @G2W943Floor cap
  · exact closeToken 2 959 507375 7 G2W959R (by unfold maskedFlat; decide +kernel) @G2W959Floor cap
  · exact closeToken 2 1007 16236015 8 G2W1007R (by unfold maskedFlat; decide +kernel) @G2W1007Floor cap
  · exact closeToken 2 1022 507375 7 G2W1022R (by unfold maskedFlat; decide +kernel) @G2W1022Floor cap
end FreeWire

theorem compactLowerIf (x511 : ∀ k ≤ 11, ¬LiveWord (lcMask 156) (lcGoal 156) k 1 (rootWords full123883Bank 511).toFinset) :
    Lower 33554431 full123883Raw 16065763 12 := by
  apply full123883Joint (fun live sub => Mono.monoFull live sub)
  intro t low _ i hi k cap raw pack
  have mem := stockOfLive hi (by omega) pack
  rcases eq_or_ne t 1 with rfl|n1
  · exact oneCompact (x511 k cap) mem cap raw pack
  rcases eq_or_ne t 2 with rfl|n2
  · exact FreeWire.twoOrbitPhysical (fun _ h => FreeWire.twoSlim h cap)
      (Minor33553439w493p4.closes495 cap) (Walk511p5.root511t2 k cap) mem cap raw pack
  by_cases full : i=1023
  · subst i
    have count := (liveWordSize raw).2
    have allPins : (rootWords full123883Raw 1023).toFinset.card=10 := by decide +kernel
    omega
  · have sub : ∀ x∈signedStocks, x≠1023 → x∈FreeWire.threeRoots := by decide +kernel
    exact FreeWire.manyNegative (by omega) (sub i mem full) cap raw

namespace TensorCuts
def spread4 (q : Nat) := ((q&&&1) ||| ((q&&&2)<<<11) ||| ((q&&&4)<<<22) ||| ((q&&&8)<<<33))
def expand (w : Nat) :=
  let v := spread4 w ||| (spread4 (w>>>4)<<<48) ||| (spread4 (w>>>8)<<<96) ||| (((w>>>12)&&&1)<<<144)
  (v*4095) ||| ((((w>>>13)*((2^156-1)/4095)))<<<156)
def f0 : CheapGrade.Bound := ⟨expand 28628963, [0xa00180,0x140060,0xc003,0x1001600,0x5140,0x40482,0x200221].map expand, 9, [1,2,0x4000,32,0x40000,64,0x14c063,0x200000,128,0x100,0xa0c183,0xb401e0,0x200,0x20c223,0x340261,0xa003a1,0x400,0x4c483,0x1404e2,0xa40582,0x2406a3,0x1000,0xd143,0x145160,0xa051c0,0x205361,0x455c2,0x100d603,0x1141660,0x1201621,0x1041682,0x1005740,0x1a01780].map expand⟩
def back0 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([96,84,24,164,166,24,24,24,24,24,72,161,24,60,163,157,12,24,0,158,144,120,24,108,167] : List Nat).getD i.val 24)
set_option maxRecDepth 10000 in
theorem f0Good : Grade.Floor f0.mask f0.pins ((lcGoal 156) &&& f0.mask) f0.lower 1 := by
  exact Grade.floorRelabel back0 Minor29223963w381p6.rawFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
def f1 : CheapGrade.Bound := ⟨expand 28776428, [0xa00180,0x140060,0x3000c,0x1001600,0x11140,0x40488,0x200224].map expand, 9, [4,8,0x10000,32,0x40000,64,0x17006c,0x200000,128,0x100,0xa3018c,0xb401e0,0x200,0x23022c,0x340264,0xa003a4,0x400,0x7048c,0x1404e8,0xa40588,0x2406ac,0x1000,0x3114c,0x151160,0xa111c0,0x211364,0x515c8,0x103160c,0x1141660,0x1201624,0x1041688,0x1011740,0x1a01780].map expand⟩
def back1 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([96,84,0,164,166,0,0,0,0,0,72,161,0,60,163,159,36,0,24,160,144,120,0,108,167] : List Nat).getD i.val 0)
set_option maxRecDepth 10000 in
theorem f1Good : Grade.Floor f1.mask f1.pins ((lcGoal 156) &&& f1.mask) f1.lower 1 := by
  exact Grade.floorRelabel back1 Minor29223963w381p6.rawFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
def f2 : CheapGrade.Bound := ⟨expand 33296032, [0xe00080,0x1c0020,0x40480,0x200220,0x480800].map expand, 8, [32,0x40000,0x80000,0x200000,128,0x400000,0xfc00a0,0x3c0220,0xe002a0,0x1c04a0,0xe40480,0x2406a0,0x5c0820,0xe80880,0x680a20,0x4c0c80].map expand⟩
def back2 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([0,0,0,0,0,0,0,0,0,0,84,164,165,0,166,161,60,162,0,163,120,108,132,0,167] : List Nat).getD i.val 0)
set_option maxRecDepth 10000 in
theorem f2Good : Grade.Floor f2.mask f2.pins ((lcGoal 156) &&& f2.mask) f2.lower 1 := by
  exact Grade.floorRelabel back2 Minor24894464w236p4.rawFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
def f3 : CheapGrade.Bound := ⟨expand 16646332, [0xe00080,0x1c0020,0x40088,0x200024,0x480010].map expand, 8, [32,0x40000,0x80000,0x200000,0x3c0024,128,0x1c00a8,0x2400ac,0x400000,0x5c0030,0x680034,0x4c0098,0xe000a4,0xe40088,0xe80090,0xfc00a0].map expand⟩
def back3 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([0,0,0,0,0,0,0,0,0,0,84,164,165,0,166,161,60,162,0,163,36,24,48,0,160] : List Nat).getD i.val 0)
set_option maxRecDepth 10000 in
theorem f3Good : Grade.Floor f3.mask f3.pins ((lcGoal 156) &&& f3.mask) f3.lower 1 := by
  exact Grade.floorRelabel back3 Minor24894464w236p4.rawFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
def f4 : CheapGrade.Bound := ⟨expand 31521537, [0xe00100,0xe001,0x5100,0x200201,0x402800].map expand, 8, [1,0x2000,0x4000,0x200000,0x400000,0x100,0xe0e101,0x20e201,0xe00301,0x40e801,0xe02900,0x602a01,0xf101,0xe05100,0x205301,0x407900].map expand⟩
def back4 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([12,12,12,12,12,12,12,12,12,12,96,164,165,12,166,157,0,156,12,158,144,108,132,12,167] : List Nat).getD i.val 12)
set_option maxRecDepth 10000 in
theorem f4Good : Grade.Floor f4.mask f4.pins ((lcGoal 156) &&& f4.mask) f4.lower 1 := by
  exact Grade.floorRelabel back4 Minor24894464w236p4.rawFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
def f5 : CheapGrade.Bound := ⟨expand 18676802, [0x1c0040,0xe002,0x5040,0x40402,0x82800].map expand, 8, [2,0x2000,0x4000,0x40000,0x80000,64,0x1ce042,0x4e402,0x1c0442,0x8e802,0x1c2840,0xc2c02,0xf042,0x1c5040,0x45442,0x87840].map expand⟩
def back5 (i : Fin 312) : Fin 312 := Fin.ofNat _ (([0,0,0,0,0,0,0,0,0,0,72,161,162,0,163,157,12,156,0,158,144,120,132,0,167] : List Nat).getD i.val 0)
set_option maxRecDepth 10000 in
theorem f5Good : Grade.Floor f5.mask f5.pins ((lcGoal 156) &&& f5.mask) f5.lower 1 := by
  exact Grade.floorRelabel back5 Minor24894464w236p4.rawFloor (by decide +kernel) (by decide +kernel) (by decide +kernel)
def facts : List CheapGrade.Bound := [f0,f1,f2,f3,f4,f5]
set_option maxRecDepth 10000 in
theorem ready : CheapGrade.Ready (lcMask 156) (lcGoal 156) 1 facts := by
  intro f hf
  simp only [facts,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨f0Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f1Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f2Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f3Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f4Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
  · exact ⟨f5Good,by decide +kernel,by unfold maskedFlat; decide +kernel,by decide +kernel⟩
def good (k t : Nat) (ws : List Nat) := Tensor511.guard 3 k t ws && CheapGrade.allow 1 facts k t ws
theorem admissible : WalkGuard.Admissible good := fun nd v le => Bool.and_eq_true_iff.mpr
  ⟨Tensor511.guardLive 3 nd v le,CheapGrade.allowed ready nd v le⟩
end TensorCuts

namespace Minor33554431w511p15
def tagWord0 : Array Nat := #[0x8c,0xb3,0x9d,87,0x77,0xcf,78,69,0xeb,0x66,35,70,85,22,60,0xe7,0xbe,0xa4,69,0,0,0x6a,0,0xa8,1,0xa2,0x97,44,0xf6,13,0,0x95]
def tagWord1 : Array Nat := #[28,0xbd,0x7a,49,0xb9,71,0xb5,36,0xed,25,0xb5,0x9b,43,0x82,0x8b,0,0xdb,0x94,0x85,45,0,20,9,0,66,0x79,0x87,0x92,0,23,47,0xd9]
def tagWord2 : Array Nat := #[61,0xce,0xd5,0xe5,0x6d,0xf2,0x93,0xae,0xa4,98,1,0x7c,0xa4,0,0x66,14,0xc1,28,0xf8,0x6e,50,0xd7,0xd4,0x9e,0,41,0xa2,6,0xb1,0,76,0xe8]
def tagWord3 : Array Nat := #[6,0xde,0x81,0x99,0,40,0xc7,93,0,90,32,0x87,0xb8,0xa7,0,0,0x89,0x7b,0x6e,0xe8,0x94,0x96,0xb9,60,0,0,0,0xa4,0,49,0xfc,59]
def tagWord4 : Array Nat := #[0xdd,41,0x87,62,0x86,0xb4,0xda,68,0,0xfa,0xd6,0xa5,7,71,88,2,0,0x7c,0,0x96,0xfb,0xaa,23,0,10,54,34,36,0x6d,82,15,93]
def tagWord5 : Array Nat := #[0xdb,0x76,35,0xb7,0xb3,46,0xa2,5,14,0x90,60,65,66,0,58,0x9b,0,0xfe,0xf6,98,77,23,0x89,0x83,0xd5,0x7b,77,0xd1,0x87,0xbc,0xf0,0xcf]
def tagWord6 : Array Nat := #[44,6,0,39,68,0,0xa9,52,27,0x7d,0x72,0,47,0x69,0xbd,0,0,0,0,0x8b,0xf9,0xc5,80,34,39,0,0x8b,0xc2,0x78,0x91,98,0x75]
def tagWord7 : Array Nat := #[63,5,0xec,0,0,5,0xd1,65,0xf0,17,0xea,2,0,0x98,0x99,0,74,0x95,0,0xd6,89,0,0x8c,69,0,0xe2,37,0xd7,0x71,0,0xa9,0x6e]
def tagWord8 : Array Nat := #[0xc7,94,0,0xb3,0xc5,0xf3,0xba,0,0,0x9a,0,70,0xd2,0,90,35,0xb9,0xcc,0xfa,0,55,0xe7,0,84,0,0,0xcb,0xd5,0xc0,0xcc,0x7d,0]
def tagWord9 : Array Nat := #[0,0xbd,0xda,0xa3,0x88,0xfc,0xbb,0x88,89,0xa8,0x67,82,35,0xa2,0xa3,0,0,6,0x68,56,0xc1,0xdb,1,0xe5,0xd5,77,40,0xb2,0x76,0x88,0xb2,0]
def tagWord10 : Array Nat := #[17,0xba,62,0,0,0xe8,0xbb,0,0,53,14,0,0,0xe7,0x98,0x98,0x80,0xcb,79,0,0x73,25,0,22,0x79,0xbf,0xdb,0xd1,54,0,0x6b,0xdf]
def tagWord11 : Array Nat := #[0xe5,30,31,0x8a,0xb6,0x77,24,0xb9,41,0x9a,0x88,0x6e,1,0xd9,0x86,0xcc,0xaa,0xf5,0x99,65,0xa5,47,0x77,0,0xad,0xe3,42,0x79,43,97,83,0xde]
def tagWord12 : Array Nat := #[24,0x7e,0,0xaa,32,0x89,35,0x8f,33,0x8a,0x77,0x71,0xe3,0x9d,71,0xb9,74,0xf5,40,57,0xa1,0xf1,0x9f,0xeb,0xcd,0x8b,92,33,0xaa,0xa8,0xaf,0xc1]
def tagWord13 : Array Nat := #[0x6a,0xd8,0xa9,2,11,0xbc,63,0xce,11,0xcd,0x94,0x81,0x8e,0x64,43,0,85,0x7f,0x7a,29,0xd7,0xcd,36,97,0xbf,0x93,13,0x73,0xcf,0xae,21,40]
def tagWord14 : Array Nat := #[0,69,0xa7,11,89,91,0,0xa3,84,13,0x70,20,0xc6,0x67,97,0x71,31,0xbd,0xae,0x81,28,44,0x6f,0xac,0xe1,0xab,94,0,12,0x93,0xe1,0xea]
def tagWord15 : Array Nat := #[47,0,0x80,0xc3,52,14,0xbb,0xf8,0,0,0xfe,0xda,0xd9,28,0xf6,0xbe,0x85,0xc6,0,1,0,15,0,0,0xa4,0xc8,0xc9,40,43,0xe6,0xc7,0xa2]
def tagWord16 : Array Nat := #[17,63,0xc3,0,0,91,0xdf,0x89,0xb8,0xad,0,0x72,0x66,51,29,0xdf,98,0x71,60,94,0,0,0x77,0x98,0,0xac,45,0,98,0xcc,9,0]
def tagWord17 : Array Nat := #[0xd7,0,0,0,0xd1,0,0x67,0x85,0x97,0xc8,89,0,0x6f,0x64,5,90,23,0,43,0x8e,91,0xff,0,28,28,7,0xe8,6,0x6b,67,0xc9,33]
def tagWord18 : Array Nat := #[60,0xcb,0x82,67,96,15,0,0xd7,58,0,0,0x7d,27,45,0,0x7e,39,0,0x93,0xf1,54,73,0xca,35,37,95,60,52,0x7b,56,62,0]
def tagWord19 : Array Nat := #[0xec,0,69,0xc9,51,0xb7,0xe7,30,0xc1,19,28,0xf8,0xa6,0,0x80,0,62,0,0,0,0xa9,84,0,91,0,0,12,60,0x6b,0xc0,0x65,0xa2]
def tagWord20 : Array Nat := #[89,0xce,0,0x69,71,0xb3,0x74,0xe1,66,30,3,0x89,51,34,0x9e,0,17,0,96,30,0x84,0x80,0,98,43,0x65,0x89,0xff,15,41,0x67,0]
def tagWord21 : Array Nat := #[0xb6,0x9a,49,0x94,0xe5,0x83,0xc9,0x9e,0xe1,12,26,70,72,3,87,0x7e,46,0xe2,0x74,6,0x8e,0x84,0xb2,96,0,89,0xb3,0x6f,0,0xf2,0xe7,0]
def tagWord22 : Array Nat := #[4,30,0,25,0xbf,0xae,0x8e,0,0,0,77,0,17,0xfe,0xbe,0xd8,47,0,0x9a,0xe7,0x9e,18,54,17,0x88,0xa4,0,0,0,0,0xb8,0x8f]
def tagWord23 : Array Nat := #[0,42,6,77,0,0x94,0xab,0xb4,0xf9,0xa6,0xf2,56,0xe4,88,0,0,0xd2,31,0x72,0xdb,0,0,0xe6,0,0xa0,95,0,0x8d,52,0x70,0xa1,0xfd]
def tagWord24 : Array Nat := #[0x73,0xd3,0,0x8a,0xa9,0xf4,0xfb,28,0x64,92,7,1,0xff,0,0xfc,0x6e,51,0xbe,0xa5,0,0xf0,31,0xc2,0xe4,0x97,0xe5,0xe3,0xa0,0xa8,91,89,0xa1]
def tagWord25 : Array Nat := #[0x82,0xf2,0,0,0,0,0x8f,0xa8,0x6b,0,91,83,6,74,0xd1,0xb2,0xc8,0x84,0xcd,56,0xaf,0xbd,0xe1,55,0xcb,0xbe,0xc5,0x7e,0xd5]
def tagWord (i : Nat) : Nat := (if i<416 then (if i<192 then (if i<96 then (if i<32 then tagWord0 else (if i<64 then tagWord1 else tagWord2)) else (if i<128 then tagWord3 else (if i<160 then tagWord4 else tagWord5))) else (if i<288 then (if i<224 then tagWord6 else (if i<256 then tagWord7 else tagWord8)) else (if i<352 then (if i<320 then tagWord9 else tagWord10) else (if i<384 then tagWord11 else tagWord12)))) else (if i<608 then (if i<512 then (if i<448 then tagWord13 else (if i<480 then tagWord14 else tagWord15)) else (if i<544 then tagWord16 else (if i<576 then tagWord17 else tagWord18))) else (if i<704 then (if i<640 then tagWord19 else (if i<672 then tagWord20 else tagWord21)) else (if i<768 then (if i<736 then tagWord22 else tagWord23) else (if i<800 then tagWord24 else tagWord25)))))[i % 32]?.getD 0
def sw0 : Array Nat := #[0,32,0x40000,64,0x180060,0x1ce063,0x1f007c,0x200000,0x80,0x100,0xc00180,0xe0e183,0xe3019c,0xfc01e0,0xffe1ff,0x225,0x20e227,0x23023d,0x23e23f,0x200265,0x3c0265,0x200325,0xe003a5,0xfc03e5,0x48a,0x4e48b,0x7049e,0x7e49f,0x404ca,0x1c04ea,0x4058a,0xe4058a]
def sw1 : Array Nat := #[0xfc05ea,0x2406af,0x3c06ef,0xe407af,0x48e813,0x582870,0x5c2870,0x5ce873,0x5c2970,0xc82990,0xe82990,0xe8e993,0xe829d0,0xfc29f0,0x682a35,0x68ea37,0x7c2a75,0xe82bb5,0x4c2c9a,0x4cec9b,0x5c2cfa,0xec2d9a,0x6c2ebf,0x1000,0x1f143,0x3515c,0x3f15f,0x1d5160,0x1df163,0xe151c0,0xe1f1c3,0x215365]
def sw2 : Array Nat := #[0x21f367,0x23537d,0xe153e5,0x555ca,0x5f5cb,0x755de,0x1d55ea,0x497950,0x49f953,0x5d7970,0xe979d0,0x1fcaea3,0x1fe0ebc,0x1feaebf,0x117d66f,0x1a3d78f,0x1e3fb15,0x1fbfb75,0x11ffc5a,0x1dffdda,0x100fe03,0x1031e1c,0x1001e40,0x11c1e60,0x11ffe7f,0x1201e25,0x1231e3d,0x1041e8a,0x1071e9e,0x11c1eea,0x1001f00,0x1015f40]
def sw3 : Array Nat := #[0x1e01f80,0x1e3ff9f,0x1e01fa5]
def sw (i : Nat) : Nat := (if i<64 then (if i<32 then sw0 else sw1) else (if i<96 then sw2 else sw3))[i % 32]?.getD 0
def salt0 : Array Nat := #[0x157,13,14,2,0,9,1,1,0,14,37,12,2,19,0,3,6,70,0,18,19,3,2,0,0,1,1,23,17,8,6,6]
def salt1 : Array Nat := #[44,1,23,6,4,12,5,0,5,15,4,6,8,8,8,31,0,22,16,43,18,24,12,5,5,4,0,4,0,8,2,1]
def salt2 : Array Nat := #[11,7,1,0x9b,2,4,31,2,5,23,4,9,78,16,0,3,4,12,36,2,7,5,13,17,1,19,5,11,5,0,10,4]
def salt3 : Array Nat := #[9,4,5,0xbf,11,22,0,28,12,13,19,62,7,62,63,66,24,0,0,2,24,6,1,30,3,13,5,11,4,14,8,0]
def salt4 : Array Nat := #[37,1,67,2,7,13,26,13,3,12,3,20,14,10,2,67,51,1,37,36,20,9,1,8,0x9d,15,1,1,36,2,10,15]
def salt5 : Array Nat := #[53,28,5,11,12,0,5,9,50,22,8,5,4,0,10,2,2,24,0,1,10]
def salt (i : Nat) : Nat := (if i<96 then (if i<32 then salt0 else (if i<64 then salt1 else salt2)) else (if i<128 then salt3 else (if i<160 then salt4 else salt5)))[i % 32]?.getD 0
def sr0 : Array Nat := #[0xb75da,0x1660b358,0xb2f5751d8,0x7298c9e18,0x18555dc9,0xb6e4fa958,0xb2a885198,0x10da8dd8,0xb6f5949d8,0xa6e4b3548,0x4b7274b2447,0x729879647,0x8cce598,0xb714b2157,0x386874b0497,0xc0e0eac98,0xbeed518d8,0x74b66d9,0xc0e45b918,0,0,0x547274b2417,0,0x2bfbda,0xbefd713d8,0x160eeec9,0x9ae4b3548,0x7298f9e58,0x1110a798,0x729851c47,0,0x61aee551847]
def sr1 : Array Nat := #[0x135fda,0x60a8e4ea817,0xcd0c798,0x3a4486618,0xe5a9d58,0xb710b2197,0xb698fc8d8,0xc15535858,0x729881e18,0x14d35ec9,0xb0e0b3588,0x8886698,0xc0985d898,0x161c3f89,0xb668b6158,0,0xc2e0eae88,0x14535ec9,0x483465c18,0x8690f8d98,0,0x16e22b98,0xbeed21a98,0,0xe569d58,0xbefd21398,0xb2e0a3298,0x70b908798,0,0x118b64d8,0x8a98f8c57,0x60b0e0ea887]
def sr2 : Array Nat := #[0x72a899457,0x904dd99,0xb074b64c8,0x98c4ec8,0xa81dcd9,0xb2990c2d8,0xc0e06b898,0x72a871d48,0xaf54b7258,0x72b8b1558,0xb27486298,0x155dda,0xbef4ea8d8,0,0xae3437858,0x617074b2487,0x8ee0e8e98,0x155bfb59,0xbf0cb21d8,0xb6a90c1d8,0x7260b2547,0xa87d5c8,0xc0e4eab58,0x396874b0657,0,0x82a8a1457,0x9c6dc98,0xb71550957,0xb2e551958,0,0x189753d8,0xbf0d509d8]
def sr3 : Array Nat := #[0x7274b3458,0x48848c718,0x7274b2758,0x165b53d8,0,0xc160ee8c8,0x5474b44d8,0xb70cb21d8,0,0x72a869c58,0xaee551c58,0x119fa6d8,0x729869c58,0x70a8b1598,0,0,0xa8e551d18,0xb6a8d4958,0xbf1cb11d8,0x8aa908557,0xaf5555a58,0x587298b1447,0xb6910c398,0x2c182f418,0,0,0,0x4c7cd4c58,0,0x7ea9085d8,0x17e49ad8,0x70747a687]
def sr4 : Array Nat := #[0xc08d658,0x54508d458,0xccd4f18,0x527274b2447,0x900de99,0x7298b1d58,0x86fd20798,0xaee46b858,0,0x3c7074b2497,0x195fda,0x72e131e18,0x394074b2457,0x9ee5a0e47,0xae182fa18,0x707452c87,0,0x7e9108798,0,0x507274b2447,0xaf5155898,0x729829e18,0x7074b6498,0,0xbc8d718,0xaee42ba18,0x72a8c0d47,0x386274b0497,0x4d7274b2447,0xb6e590b58,0x1c3f9a,0x5484d4558]
def sr5 : Array Nat := #[0x10112697,0x8698f8cd8,0x10512657,0xb35575358,0x2cfbda,0xb6e51a157,0x1a305fc18,0xb75594b58,0xb6e0d2b18,0xb2b8cd398,0x537274b2447,0xb300ea297,0xbf0d90bd8,0,0x9ae4eae48,0x98e8b3507,0,0x11531e58,0x72a8e9c58,0x74b64d9,0xc2a8eccc8,0x984dcd9,0xb304ea257,0x544485518,0xb6c8d4b58,0xfd816d8,0xb70d509d8,0xb6e4b3158,0xb2b8d5358,0x70508b618,0xe531e59,0x8f0cb05d8]
def sr6 : Array Nat := #[0x54182dc18,0xb2b8ec3d8,0,0x829908657,0xb290a5298,0,0x7446cd9,0x72c908758,0x6072745a817,0xe569e58,0xb090b5588,0,0xeeeda,0xb2e08b318,0x393a5cb2457,0,0,0,0,0x2a7f9a,0xb2a8a50d8,0xc16125988,0x396274b0557,0x2bfeda,0x4c848c658,0,0x587074b2487,0xbefd312d8,0x7aed21c98,0xaee0b3198,0xaf54b7058,0x3a305ec18]
def sr7 : Array Nat := #[0x7274b2558,0x7098b1598,0xb6c8b43d8,0,0,0x72b8e8e58,0xae5837058,0xbef521998,0x7084d2718,0xb2e50a358,0x7298f9c58,0xb6990c2d8,0,0xc290ece88,0xb664b6198,0,0x70a8e8e98,0x1dfeda,0,0x487074b0497,0xc15dc3898,0,0x9ae551d48,0xc154ee958,0,0xc150ee898,0x4c74b44d8,0x9ae521f08,0x100eae98,0,0x7074b2d98,0x109db4d8]
def sr8 : Array Nat := #[0x7274b2c58,0x2ffbda,0,0x145cbf49,0x7e99086d8,0x165162d8,0x72b559c17,0,0,0x903dd99,0,0x9045d99,0x9ce589547,0,0xb6e5a8957,0x86fd306d8,0x104eae58,0x727ccad18,0xace551857,0,0x17e131d8,0x72a859d18,0,0x725083618,0,0,0xab50b7118,0xc03467858,0xe561c57,0x125f9a,0x385474b0497,0]
def sr9 : Array Nat := #[0,0x901de99,0x394c84c8617,0x60a8e531817,0xc0e063918,0xb4b895317,0xab5155918,0x16135ec9,0x10571758,0xc07466858,0x7298b1758,0xaf5555858,0x7074b3698,0x86f520d98,0x72a909558,0,0,0x72a8a1d58,0xe11b598,0xbf0d20b98,0xaea835858,0xb30551157,0xb2e483318,0xe0eae99,0xc15ea7898,0xc35dc3a88,0xc161cb948,0x72b908758,0x72a8e8f58,0x3464b6518,0x4c7cccc98,0]
def sr10 : Array Nat := #[0xbf1ce8ad8,0xc0e531b58,0x98e8eae07,0,0,0x8ff5a,0xb098b54c8,0,0,0x70a869c98,0xc161358c8,0,0,0xb29885298,0x10e125d8,0x16d9cb98,0x61aee0b3087,0xb690d4b18,0xaee033a18,0,0xbeeceaad8,0x7298a9457,0,0x7298f0c57,0x48508d618,0x70c8b1598,0xb2a88d158,0xb2b8a52d8,0xe44bd59,0,0x5484cc598,0x6474b44d8]
def sr11 : Array Nat := #[0xaf55c3a18,0x1010a798,0xb6c8a4ad8,0x483435c18,0xa815cd9,0xbf1dd9ad8,0x7074b2498,0x7274a2e58,0x165753d9,0x72745ae18,0xbd0c798,0xab50eea18,0x548484598,0x70888a617,0x1fbfda,0x7ea8a14d8,0xbf1de99d8,0x72b429c17,0x705873588,0xa6e0b3588,0x10f7da,0x86a9085d8,0x16d94bd9,0,0x4884d4718,0xb6c8ccb98,0x185cbf49,0xb6c884b98,0xb2b885398,0xa674b64c8,0x16d1e1d8,0x72a8e0c57]
def sr12 : Array Nat := #[0x57aae0b3017,0xb2e581257,0,0xb6e0fa998,0xe41be59,0xa2e4eae48,0xb2b8fd1d8,0x9845cd9,0xb6e50a358,0xbef5318d8,0x39545081417,0xb6c8fc9d8,0x983dcd9,0xb70d20b98,0x729871e48,0x3a58764c8,0xb2e531a58,0xb45dc98,0x888e658,0x3e7074b2497,0x55a874b6017,0x11590f58,0xb71530a57,0x86f530cd8,0x1151a557,0x4c7074b2487,0x7074b2798,0x72c8b1758,0xb6c8b41d8,0x7098e8e98,0x165853d8,0xb6e551958]
def sr13 : Array Nat := #[0x16db4bd8,0x707462e18,0xb2e112297,0x4c582d498,0x10551d58,0x517274b2447,0x5970748a217,0x7264b3518,0xaee0b3498,0xc0e4eaa58,0xa874b6498,0xbf0d30ad8,0xb2748e258,0x72a908d58,0x728cca517,0,0xc0906d898,0x869108798,0x7274b2658,0xa8e531e18,0x725823447,0x1efdda,0x8ac8b0557,0xaf56a7a18,0xc35d558c8,0x17594bd8,0xbf08ea0d7,0x114fad58,0xc35cb70c8,0xaf51cba18,0x135eda,0x17e519d8]
def sr14 : Array Nat := #[0,0xc09065918,0x161cbf49,0x144b75c9,0x175fda,0x307dda,0,0x727cb3558,0x119eacd8,0x7060b2587,0x114b3558,0xb698d4a58,0xfd126d8,0xbe74b60d8,0x396874b0457,0x728882617,0xaee06b898,0x39547458c17,0xe581e58,0x8a9908657,0x307bda,0xb2fcea2d8,0x70748ae18,0xb2e4a3258,0x57a8e4b3017,0x587274b2447,0x60707462817,0,0xc0e4eac58,0x709869c98,0x7074b3498,0x17e32ad8]
def sr15 : Array Nat := #[0x82b8e8657,0,0x14d55dc9,0x2dfbda,0x72a8e8d58,0x14dc3f89,0x7298c0e47,0xaee4b3358,0,0xc2e4eae48,0x60b0e4ea847,0xb0e4b3548,0xe112e98,0x4c4485618,0x4c84d4658,0x72a8c9d18,0x72345bc18,0x16dacbd8,0,0x60729859817,0,0x70b889718,0,0,0x110fad98,0xc15135898,0x7274b2d58,0xae342f898,0xc15535958,0xb70d30ad8,0x72a821c47,0xaf5525a18]
def sr16 : Array Nat := #[0xae9035a18,0xb2e0eaa98,0x703463c18,0,0,0x4c305dc18,0x3a7274b2417,0x12a18dd8,0xc0e46b858,0x7298b1c58,0,0xc0345f898,0x10efda,0x617274b2447,0xbf18b20d7,0xb2e171398,0x70c8e8e98,0x507074b2487,0x707472e88,0xb88d759,0,0,0x9ae0b3588,0x383a5cb2497,0,0xb6e0b3198,0xb6e190b98,0,0xc0305f918,0x72a8b1558,0xb6e11a197,0]
def sr17 : Array Nat := #[0xbefcea2d8,0,0,0,0x57a8e551817,0,0xb690fc998,0xac6dc98,0x9a74b64c8,0x8699086d8,0xb2a90c1d8,0,0x383a5872487,0x1658d3d8,0xe4eae59,0xb6e531a58,0x537074b2487,0,0xb2908d318,0xc09865858,0x4fdda,0xb2b8ec2d8,0,0x72e0b3518,0x70848a718,0x727482e18,0xaee551b58,0x9015e99,0x1050a758,0x7274b3658,0xbeecb30d8,0x72582b518]
def sr18 : Array Nat := #[0x7274b6458,0xaae0b3518,0x184b75c9,0xbef4b31d8,0x72747a647,0x70c908798,0,0x72b539c17,0x705833518,0,0,0x5468ccd18,0xc15d25898,0xe589d58,0,0xb2fd511d8,0x727452c47,0,0xae582f098,0x3a7074b2417,0xeefda,0x396274b0457,0xb0e551d48,0x6172a8e8c47,0x9ae531e48,0xe541c57,0x729909658,0x1cbf5a,0xbce531857,0x7274b2458,0xc154ee858,0]
def sr19 : Array Nat := #[0xb2e10a398,0,0xc0745e898,0xb2fd21398,0x8ac8d8f17,0xd7f5a,0x2aff5a,0x8ee0b1598,0xa2e0b3588,0xfeda,0x70c8d0f18,0x708cd2517,0x110b3598,0,0x729859e18,0,0x8e74b44d8,0,0,0,0xb75194b98,0xab5135a18,0,0xb35175398,0,0,0x72e151d18,0xb6e4cab18,0xc8d4f59,0x1150a758,0xb2ed752d8,0x7074b2c98]
def sr20 : Array Nat := #[0xbeed31ad8,0xb77da,0,0x74b65d9,0x8cd6558,0xb6ed94ad8,0xb30531257,0xa274b64c8,0x70b8b1598,0xc155c3918,0x1111a597,0xb6a8cc998,0xbef5519d8,0xb698cca98,0x707cd2d18,0,0x72a829d18,0,0x7eed514d8,0x7284ca718,0xe569f58,0xe5a1e58,0,0x5c74b44d8,0xaee4b3458,0x11551d58,0x21bfda,0x72a8a1c58,0xc35d25a88,0xbefd511d8,0xe4b3559,0]
def sr21 : Array Nat := #[0xaee4b3158,0xc156a7918,0xc15eaf858,0xa8e4b3518,0x385c7488617,0xaea82d898,0xb2e512257,0x6468b4558,0x82b891717,0x72b8e8f58,0x9ae0eae88,0x580f4d9,0x72a819c58,0xc161c3988,0xe551d59,0xc15dcb858,0x14ceeec9,0x54745cc98,0xb2988d258,0xaf50b7098,0x82a908557,0x16dac9d8,0x72a879547,0x7298b1658,0,0x72a881d18,0xc0e531a58,0x72a8e8e58,0,0xc0e531c58,0xc151cb918,0]
def sr22 : Array Nat := #[0x4c84cc698,0x527074b2487,0,0x10d1a5d8,0x72e0eae18,0x8efce86d8,0x54848c558,0,0,0x14555dc9,0x4d7074b2487,0,0x4c68cce18,0x115a8d57,0x155fda,0x10581657,0x10ffda,0,0x4c8484698,0x384074b2497,0x125f96d8,0xb2fd312d8,0xa80dcd9,0xe04bd99,0x394c7cc8c17,0x10531e58,0,0,0,0,0xb2b88d358,0xb8c8dcb17]
def sr23 : Array Nat := #[0,0x7298b1558,0xb6c88cb58,0x16da4bd8,0,0x7074a2e98,0x7eed21698,0x728482718,0xe512e58,0xaee551958,0x397074b2417,0xc2e0b3588,0x60b0e531847,0xc274b64c8,0,0,0x7eb8e86d8,0xb42dc98,0xc35dcba48,0xc15525918,0,0,0xc2e531e48,0,0xe529e47,0xb2e4eaa58,0,0xe51b558,0x5c748c658,0x86c8b05d8,0x557074b2417,0x729908e58]
def sr24 : Array Nat := #[0xd4d4d58,0x47dda,0,0x86fd505d8,0xb2910c398,0x60aae0ea817,0xe01be99,0x7e90a1698,0xa2e0eae88,0x727472e48,0x108ee4d8,0xa7eda,0xb2e571358,0,0xb6e10a398,0xaae0eae18,0x14dcbf49,0x100a3698,0x61aee4b3047,0,0xaa74b6458,0x7074b2598,0xe549d47,0x72c8b1558,0x517074b2487,0x70b8e8e98,0x16e2ab58,0x7068b3518,0x165852d8,0x87f9a,0x7fdb,0x545085498]
def sr25 : Array Nat := #[0x72c8e8e58,0x729849c58,0,0,0,0,0x393a5872447,0xc0e0eaa98,0x16603398,0,0x487cd4d18,0xffdda,0x104a3658,0x1feda,0x1a182fc18,0x705823487,0x703433c18,0xe0b3799,0x7298e8e58,0x72a8e9e58,0x72342bc18,0x11a124d7,0xae906d898,0xa8e4eae18,0x72b459c17,0x725873548,0xcff9a,0x707cb3598,0x1657d398]
def sr (i : Nat) : Nat := (if i<416 then (if i<192 then (if i<96 then (if i<32 then sr0 else (if i<64 then sr1 else sr2)) else (if i<128 then sr3 else (if i<160 then sr4 else sr5))) else (if i<288 then (if i<224 then sr6 else (if i<256 then sr7 else sr8)) else (if i<352 then (if i<320 then sr9 else sr10) else (if i<384 then sr11 else sr12)))) else (if i<608 then (if i<512 then (if i<448 then sr13 else (if i<480 then sr14 else sr15)) else (if i<544 then sr16 else (if i<576 then sr17 else sr18))) else (if i<704 then (if i<640 then sr19 else (if i<672 then sr20 else sr21)) else (if i<768 then (if i<736 then sr22 else sr23) else (if i<800 then sr24 else sr25)))))[i % 32]?.getD 0
def dil0 : Array Nat := #[0,1,0x1000,0x1001,0x1000000,0x1000001,0x1001000,0x1001001,0x1000000000,0x1000000001,0x1000001000,0x1000001001,0x1001000000,0x1001000001,0x1001001000,0x1001001001]
def dil (i : Nat) : Nat := dil0[i % 32]?.getD 0
def decodeWord (c : Nat) :=
  let lo := ((dil (c % 16)) ||| ((dil ((c>>>4) % 16))<<<48) ||| ((dil ((c>>>8) % 16))<<<96) ||| (((c>>>12) % 2)<<<144))*4095
  lo ||| (((c>>>13)*((0x1001001 <<< 60 ||| 0x1001001001001) <<< 60 ||| 0x1001001001001))<<<156)
def pins : List Nat := [(((((0x7 <<< 60 ||| 0x7007007007007) <<< 60 ||| 0x7007007007007) <<< 60 ||| 0x7007000000000) <<< 60 ||| 0x0) <<< 60 ||| 0xffffff),(((((0x18 <<< 60 ||| 0x18018018018018) <<< 60 ||| 0x18018018018018) <<< 60 ||| 0x18018000000000) <<< 60 ||| 0x0) <<< 60 ||| 0xfffffffff000000),(((((0xe0 <<< 60 ||| 0xe00e00e00e00e0) <<< 60 ||| 0xe00e00e00e00e0) <<< 60 ||| 0xe00e0000000000) <<< 60 ||| 0xffffff) <<< 60 ||| 0x0),(((((0x700 <<< 60 ||| 0x700700700700700) <<< 60 ||| 0x700700700700700) <<< 60 ||| 0x700700000000000) <<< 60 ||| 0xffffff000000) <<< 60 ||| 0x0),(((((0x800 <<< 60 ||| 0x800800800800800) <<< 60 ||| 0x800800800800800) <<< 60 ||| 0x800800fffffffff) <<< 60 ||| 0xfff000000000000) <<< 60 ||| 0x0),(((((0x100 <<< 60 ||| 0x100100100100100) <<< 60 ||| 0x100100100100100) <<< 60 ||| 0x100100000000000) <<< 60 ||| 0xfff000000000fff) <<< 60 ||| 0xfff000fff),(((((0x20 <<< 60 ||| 0x20020020020020) <<< 60 ||| 0x20020020020020) <<< 60 ||| 0x20020000000fff) <<< 60 ||| 0xfff000000) <<< 60 ||| 0xfff000fff000),(((((0x241 <<< 60 ||| 0x241241241241241) <<< 60 ||| 0x241241241241241) <<< 60 ||| 0x241241000fff000) <<< 60 ||| 0x0) <<< 60 ||| 0xfff000000000000),(((((0xa <<< 60 ||| 0xa00a00a00a00a) <<< 60 ||| 0xa00a00a00a00a) <<< 60 ||| 0xa00afff000000) <<< 60 ||| 0xfff000fff000) <<< 60 ||| 0x0)]
def slot (x : Nat) :=
  let i := ((x/181)+salt (x % 181)) % 829
  if tagWord i == x % 256 then i else 829
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | j+1,x => if x=0 then [] else decodeWord (sw (x % 128)) :: unpack j (x/128)
def bank (i : Nat) : SignedMemo.State :=
  let v := sr i
  (v % 16,(v/16) % 4,unpack 12 (v/32768) ++ rootWords pins ((v/64) % 512))
def testN (i : Nat) := WalkGuard.one TensorCuts.good bank slot 829 i
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem automaticDirect (a n : Nat) (p : treeBlock a n testN=true := by
  iterate 3 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel) : treeBlock a n testN=true := p
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem automaticRows (a n : Nat) (p : treeBlock a n testN=true := by
  apply WalkGuard.rowChunk
  iterate 7 (all_goals apply FreeWire.splitBlock)
  all_goals as_aux_lemma => decide +kernel) : treeBlock a n testN=true := p
theorem chunkJoin {a l r : Nat} (x : treeBlock a l testN=true) (y : treeBlock (a+l) r testN=true) : treeBlock a (l+r) testN=true := @treeBlock_merge a l r testN x y
end Minor33554431w511p15

namespace WalkGuard
open SignedMemo
variable (good : Nat → Nat → List Nat → Bool)
def cell (bank : Nat → State) (place : Nat → Nat) (N i a b : Nat) :=
  let st := bank i
  forceWords st.2.2 fun ws =>
  decide ws.Nodup && decide (ws.length≤12) && !ws.contains (lcGoal 156) &&
    match st.1,ws[a]? with
    | fuel+1,some w => !gated good bank place N fuel st.2.1 ws ||
      (let go := fun u => CutFast.lcUFast 156 (permit good bank place N (fuel+1)) fuel u [ws]
       let spare := fuel+2-(ws.length+st.2.1)
       !(decide (b=0) && decide (0<st.2.1) && lcFastUn 156 st.2.1 spare ws w (go (st.2.1-1))) &&
       match ws[b]? with
       | some v => !arc (go st.2.1) 156 st.2.1 spare ws w v
       | none => true)
    | _,_ => true
theorem rowOfCells {bank place N i a} (all : ∀ b<12, cell good bank place N i a b=true) :
    row good bank place N i a=true := by
  let st := bank i
  let ws := st.2.2
  have first := all 0 (by decide)
  simp only [cell,forceWords_eq,Bool.and_eq_true] at first
  simp only [row,forceWords_eq,Bool.and_eq_true]
  refine ⟨first.1,?_⟩
  cases k : (bank i).1 with
  | zero => rfl
  | succ fuel =>
    cases e : (bank i).2.2[a]? with
    | none => rfl
    | some w =>
      by_cases gate : gated good bank place N fuel (bank i).2.1 (bank i).2.2=true
      · simp only [gate,Bool.not_true,Bool.false_or,Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro hit
        simp only [stepRow,Bool.or_eq_true] at hit
        rcases hit with un|bin
        · simp only [k,e,gate,Bool.not_true,Bool.false_or,decide_true,Bool.true_and,un,Bool.false_and] at first
          simp_all
        · obtain ⟨v,vm,yes⟩ := List.any_eq_true.mp bin
          obtain ⟨b,eb⟩ := List.mem_iff_getElem?.mp vm
          have len := of_decide_eq_true first.1.1.2
          have bo := (List.getElem?_eq_some_iff.mp eb).1
          have h := all b (by omega)
          simp [cell,forceWords_eq,k,e,gate,eb,yes] at h
      · simp [show gated good bank place N fuel (bank i).2.1 (bank i).2.2=false from Bool.eq_false_iff.mpr gate]
end WalkGuard

namespace Minor33554431w511p15
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleRow (a : Nat) (pr : WalkGuard.row TensorCuts.good bank slot 829 798 a=true := by
  apply WalkGuard.rowOfCells
  intro b hb
  interval_cases b <;> as_aux_lemma => decide +kernel) : WalkGuard.row TensorCuts.good bank slot 829 798 a=true := pr
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimRow0 : WalkGuard.row TensorCuts.good bank slot 829 798 0=true := singleRow 0
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimRow1 : WalkGuard.row TensorCuts.good bank slot 829 798 1=true := singleRow 1
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimRow2 : WalkGuard.row TensorCuts.good bank slot 829 798 2=true := singleRow 2
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimRow3 : WalkGuard.row TensorCuts.good bank slot 829 798 3=true := singleRow 3
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimRow4 : WalkGuard.row TensorCuts.good bank slot 829 798 4=true := singleRow 4
def Ews : List Nat := (bank 798).2.2
def ea (a : Nat) := Ews.getD a 0
def ers (a b : Nat) := (Ews.erase (ea a)).erase (ea b)
def exm (a b : Nat) (d : Bool) := binWord d (ea a) (ea b)
def ego := CutFast.lcUFast 156 (WalkGuard.permit TensorCuts.good bank slot 829 11) 10 1 [Ews]
def ebank (a b : Nat) (d : Bool) (m : Nat) :=
  let z := exm a b d
  match m with
  | 0 => z :: ers a b
  | 1 => z :: ea a :: ers a b
  | 2 => z :: ea b :: ers a b
  | _ => z :: Ews
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem childArc (a b : Nat) (op : Bool) (hx : exm a b op ≠ lcGoal 156)
    (h0 : ego (ebank a b op 0)=false) (h1 : ego (ebank a b op 1)=false)
    (h2 : ego (ebank a b op 2)=false) (h3 : ego (ebank a b op 3)=false) :
    lcFastBin 156 1 2 Ews (ers a b) (lcCov 156 1 (ers a b)) (ea a) (ea b) (exm a b op) ego = false := by
  simp only [ebank] at h0 h1 h2 h3
  simp [lcFastBin,lcForceEq,hx,h0,h1,h2,h3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rootCell (a b : Nat) (nz : b≠0) (existsA : Ews[a]? = some (ea a))
    (existsB : Ews[b]? = some (ea b)) (both : ∀ d, lcFastBin 156 1 2 Ews (ers a b) (lcCov 156 1 (ers a b))
    (ea a) (ea b) (exm a b d) ego = false) : WalkGuard.cell TensorCuts.good bank slot 829 798 a b=true := by
  have bounds : Ews.Nodup ∧ Ews.length≤12 ∧ lcGoal 156 ∉ Ews := by decide +kernel
  have depth : (bank 798).1 = 10+1 := by decide +kernel
  have grade : (bank 798).2.1 = 1 := by decide +kernel
  have spare : 10+2-(Ews.length+1)=2 := by decide +kernel
  simp only [WalkGuard.cell,SignedMemo.forceWords_eq,depth,grade,←show Ews=(bank 798).2.2 from rfl,existsA,existsB,
    decide_eq_true bounds.1,decide_eq_true bounds.2.1,decide_eq_false nz,Bool.false_and,Bool.not_false,Bool.true_and]
  have ab : WalkGuard.arc ego 156 1 2 Ews (ea a) (ea b) = false := by
    have h0 := both false
    have h1 := both true
    simp [exm,binWord] at h0 h1
    unfold ers at h0 h1
    simp [WalkGuard.arc,lcForceEq,h0,h1]
  have ne := bounds.2.2
  have c : Ews.contains (lcGoal 156)=false := by simpa using ne
  simp only [c,Bool.not_false,Bool.true_and,spare,←show ego=CutFast.lcUFast 156 (WalkGuard.permit TensorCuts.good bank slot 829 11) 10 1 [Ews] from rfl,ab,Bool.or_true]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checkedArc (a b : Nat) (d : Bool)
    (e : exm a b d ≠ lcGoal 156 := by decide +kernel)
    (h₀ : ego (ebank a b d 0)=false := by as_aux_lemma => decide +kernel)
    (h₁ : ego (ebank a b d 1)=false := by as_aux_lemma => decide +kernel)
    (h₂ : ego (ebank a b d 2)=false := by as_aux_lemma => decide +kernel)
    (h₃ : ego (ebank a b d 3)=false := by as_aux_lemma => decide +kernel) :
    lcFastBin 156 1 2 Ews (ers a b) (lcCov 156 1 (ers a b)) (ea a) (ea b) (exm a b d) ego=false := childArc a b d e h₀ h₁ h₂ h₃
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimHard5 : WalkGuard.cell TensorCuts.good bank slot 829 798 5 3=true := by
  apply rootCell 5 3 (by decide) (by decide +kernel) (by decide +kernel)
  intro d
  cases d
  · exact checkedArc 5 3 false
  · exact checkedArc 5 3 true
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimRow5 : WalkGuard.row TensorCuts.good bank slot 829 798 5=true := by
  apply WalkGuard.rowOfCells
  intro b hb
  by_cases eq : b=3
  · subst b; exact slimHard5
  · interval_cases b <;> first | contradiction | as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimHard6 : WalkGuard.cell TensorCuts.good bank slot 829 798 6 2=true := by
  apply rootCell 6 2 (by decide) (by decide +kernel) (by decide +kernel)
  intro d
  cases d
  · exact checkedArc 6 2 false
  · exact checkedArc 6 2 true
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimRow6 : WalkGuard.row TensorCuts.good bank slot 829 798 6=true := by
  apply WalkGuard.rowOfCells
  intro b hb
  by_cases eq : b=2
  · subst b; exact slimHard6
  · interval_cases b <;> first | contradiction | as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimRow7 : WalkGuard.row TensorCuts.good bank slot 829 798 7=true := singleRow 7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimRow8 : WalkGuard.row TensorCuts.good bank slot 829 798 8=true := singleRow 8
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimRow9 : WalkGuard.row TensorCuts.good bank slot 829 798 9=true := singleRow 9
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimRow10 : WalkGuard.row TensorCuts.good bank slot 829 798 10=true := singleRow 10
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slimRow11 : WalkGuard.row TensorCuts.good bank slot 829 798 11=true := singleRow 11
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem node798 : testN 798=true := by
  apply WalkGuard.rows
  intro a ha
  interval_cases a
  · exact slimRow0
  · exact slimRow1
  · exact slimRow2
  · exact slimRow3
  · exact slimRow4
  · exact slimRow5
  · exact slimRow6
  · exact slimRow7
  · exact slimRow8
  · exact slimRow9
  · exact slimRow10
  · exact slimRow11
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem node792 : testN 792=true := by
  apply WalkGuard.rows
  intro a ha
  interval_cases a <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem node793 : testN 793=true := by
  apply WalkGuard.rows
  intro a ha
  interval_cases a <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem node794 : testN 794=true := by
  apply WalkGuard.rows
  intro a ha
  interval_cases a <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem node795 : testN 795=true := by
  apply WalkGuard.rows
  intro a ha
  interval_cases a <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem node796 : testN 796=true := by
  apply WalkGuard.rows
  intro a ha
  interval_cases a <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem node797 : testN 797=true := by
  apply WalkGuard.rows
  intro a ha
  interval_cases a <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem node799 : testN 799=true := by
  apply WalkGuard.rows
  intro a ha
  interval_cases a <;> as_aux_lemma => decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem block792 : treeBlock 792 8 testN=true := by
  apply WalkGuard.blockOfAll
  intro i lo hi
  interval_cases i
  · exact node792
  · exact node793
  · exact node794
  · exact node795
  · exact node796
  · exact node797
  · exact node798
  · exact node799
abbrev Q (a n : Nat) := treeBlock a n testN=true
theorem J {a : Nat} (p : Q a 8) (q : Q (a+8) 8) (v : Q (a+16) 8) (w : Q (a+24) 8)
    (z : Q (a+32) 8) : Q a 40 := @treeBlock_merge a 16 24 testN
  (@treeBlock_merge a 8 8 testN p q) (@treeBlock_merge (a+16) 8 16 testN v
    (@treeBlock_merge (a+24) 8 8 testN w z))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch0 : Q 0 40 := J (automaticRows 0 8) (automaticDirect 8 8) (automaticRows 16 8) (automaticDirect 24 8) (automaticRows 32 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch1 : Q 40 40 := J (automaticDirect 40 8) (automaticDirect 48 8) (automaticDirect 56 8) (automaticDirect 64 8) (automaticRows 72 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch2 : Q 80 40 := J (automaticDirect 80 8) (automaticDirect 88 8) (automaticDirect 96 8) (automaticDirect 104 8) (automaticDirect 112 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch3 : Q 120 40 := J (automaticDirect 120 8) (automaticDirect 128 8) (automaticRows 136 8) (automaticDirect 144 8) (automaticRows 152 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch4 : Q 160 40 := J (automaticRows 160 8) (automaticDirect 168 8) (automaticDirect 176 8) (automaticDirect 184 8) (automaticDirect 192 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch5 : Q 200 40 := J (automaticRows 200 8) (automaticRows 208 8) (automaticDirect 216 8) (automaticDirect 224 8) (automaticDirect 232 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch6 : Q 240 40 := J (automaticDirect 240 8) (automaticDirect 248 8) (automaticDirect 256 8) (automaticDirect 264 8) (automaticDirect 272 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch7 : Q 280 40 := J (automaticRows 280 8) (automaticDirect 288 8) (automaticDirect 296 8) (automaticDirect 304 8) (automaticDirect 312 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch8 : Q 320 40 := J (automaticRows 320 8) (automaticDirect 328 8) (automaticDirect 336 8) (automaticDirect 344 8) (automaticDirect 352 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch9 : Q 360 40 := J (automaticDirect 360 8) (automaticDirect 368 8) (automaticDirect 376 8) (automaticDirect 384 8) (automaticDirect 392 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch10 : Q 400 40 := J (automaticDirect 400 8) (automaticDirect 408 8) (automaticDirect 416 8) (automaticDirect 424 8) (automaticDirect 432 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch11 : Q 440 40 := J (automaticRows 440 8) (automaticRows 448 8) (automaticDirect 456 8) (automaticRows 464 8) (automaticDirect 472 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch12 : Q 480 40 := J (automaticRows 480 8) (automaticDirect 488 8) (automaticDirect 496 8) (automaticDirect 504 8) (automaticDirect 512 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch13 : Q 520 40 := J (automaticDirect 520 8) (automaticDirect 528 8) (automaticDirect 536 8) (automaticDirect 544 8) (automaticDirect 552 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch14 : Q 560 40 := J (automaticDirect 560 8) (automaticDirect 568 8) (automaticDirect 576 8) (automaticDirect 584 8) (automaticRows 592 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch15 : Q 600 40 := J (automaticRows 600 8) (automaticRows 608 8) (automaticDirect 616 8) (automaticDirect 624 8) (automaticDirect 632 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch16 : Q 640 40 := J (automaticRows 640 8) (automaticDirect 648 8) (automaticDirect 656 8) (automaticDirect 664 8) (automaticDirect 672 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch17 : Q 680 40 := J (automaticDirect 680 8) (automaticDirect 688 8) (automaticDirect 696 8) (automaticDirect 704 8) (automaticRows 712 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch18 : Q 720 40 := J (automaticDirect 720 8) (automaticDirect 728 8) (automaticDirect 736 8) (automaticDirect 744 8) (automaticDirect 752 8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch19 : Q 760 40 := J (automaticDirect 760 8) (automaticDirect 768 8) (automaticRows 776 8) (automaticDirect 784 8) block792
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem batch20 : treeBlock 800 29 testN=true  := (@treeBlock_merge 800 16 13 testN (@treeBlock_merge 800 8 8 testN (automaticDirect 800 8) (automaticRows 808 8)) (@treeBlock_merge 816 8 5 testN (automaticDirect 816 8) (automaticRows 824 5)))
theorem allNodes : treeBlock 0 829 testN=true := (@treeBlock_merge 0 400 429 testN (@treeBlock_merge 0 200 200 testN (@treeBlock_merge 0 80 120 testN (@treeBlock_merge 0 40 40 testN batch0 batch1) (@treeBlock_merge 80 40 80 testN batch2 (@treeBlock_merge 120 40 40 testN batch3 batch4))) (@treeBlock_merge 200 80 120 testN (@treeBlock_merge 200 40 40 testN batch5 batch6) (@treeBlock_merge 280 40 80 testN batch7 (@treeBlock_merge 320 40 40 testN batch8 batch9)))) (@treeBlock_merge 400 200 229 testN (@treeBlock_merge 400 80 120 testN (@treeBlock_merge 400 40 40 testN batch10 batch11) (@treeBlock_merge 480 40 80 testN batch12 (@treeBlock_merge 520 40 40 testN batch13 batch14))) (@treeBlock_merge 600 120 109 testN (@treeBlock_merge 600 40 80 testN batch15 (@treeBlock_merge 640 40 40 testN batch16 batch17)) (@treeBlock_merge 720 40 69 testN batch18 (@treeBlock_merge 760 40 29 testN batch19 batch20)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root511t1 {k : Nat} (cap : k≤11) : ¬LiveWord (lcMask 156) (lcGoal 156) k 1 (rootWords full123883Bank 511).toFinset := by
  apply WalkGuard.close TensorCuts.good TensorCuts.admissible (bank:=bank) (place:=slot) (N:=829) (fuel:=11)
    (fun a ha => treeBlock_at allNodes (i:=a) (Nat.zero_le _) ha) (by decide +kernel) (by decide +kernel) cap
end Minor33554431w511p15

namespace Upper
def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [10]⟩, ⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [19, 20]⟩], 21⟩
theorem upperFan : PEqualNP.MetaComplexity.FanInTwo upperCircuit := by
  intro g hg
  simp only [upperCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
theorem upperBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 upperCircuit := by
  decide +kernel
theorem upperSize : upperCircuit.size ≤ 12 := by
  decide +kernel
theorem upperRep : PEqualNP.Represents.Represents
    (fun (i j : Fin 5) => Nat.testBit 16065763 (5 * i.val + j.val)) upperCircuit := by
  decide +kernel
end Upper

theorem physicalLower (bound : Lower 33554431 full123883Raw 16065763 12) :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
      PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 16065763 (5*i.val+j.val)) C →
        12 ≤ C.size := by
  let raw : List (BitVec (5*5)) := full123883Raw.map (BitVec.ofNat 25)
  let goal : BitVec (5*5) := BitVec.ofNat 25 16065763
  let a (i j : Fin 5) := Nat.testBit 16065763 (5*i.val+j.val)
  have exclude := promiseLower raw goal a (by decide +kernel) (by decide +kernel)
    (min:=12) (budget:=11) bound (by decide)
  intro C fan represents
  by_contra! small
  exact exclude ⟨C,fan,by omega,represents⟩

end PEqualNP.Outside.V_meta_123883__k12

open PEqualNP.Outside.V_meta_123883__k12 in
theorem PEqualNP.Outside.V_meta_123883__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065763 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16065763 (5 * i.val + j.val)) C →
  12 ≤ C.size)) := by
  refine ⟨⟨Upper.upperCircuit,Upper.upperFan,Upper.upperBack,Upper.upperSize,Upper.upperRep⟩,?_⟩
  intro C fan _ represents
  exact physicalLower (compactLowerIf (fun _ h => Minor33554431w511p15.root511t1 h)) C fan represents

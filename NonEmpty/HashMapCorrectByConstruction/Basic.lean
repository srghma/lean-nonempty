module

public import NonEmpty.ListCorrectByConstruction.Basic
public import Std.Data.HashMap.Basic
public import Std.Data.HashMap.AdditionalOperations

@[expose] public section

namespace NonEmpty.HashMap

open NonEmpty.ListCorrectByConstruction

structure NonEmptyHashMap (α : Type u) (β : Type v) [BEq α] [Hashable α] where
  headKey : α
  headVal : β
  tail : Std.HashMap α β

namespace NonEmptyHashMap

@[inline] def toHashMap {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) : Std.HashMap α β :=
  m.tail.insert m.headKey m.headVal

@[inline] def singleton {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (k : α) (v : β) : NonEmptyHashMap α β :=
  ⟨k, v, ∅⟩

@[inline] def insert {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) (v : β) : NonEmptyHashMap α β :=
  if m.headKey == k then
    ⟨k, v, m.tail⟩
  else
    ⟨m.headKey, m.headVal, m.tail.insert k v⟩

@[inline] def insertIfNew {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) (v : β) : NonEmptyHashMap α β :=
  if m.headKey == k then
    m
  else
    ⟨m.headKey, m.headVal, m.tail.insertIfNew k v⟩

@[inline] instance {α : Type u} {β : Type v} [BEq α] [Hashable α] :
    Singleton (α × β) (NonEmptyHashMap α β) := ⟨fun p => singleton p.1 p.2⟩

@[inline] instance {α : Type u} {β : Type v} [BEq α] [Hashable α] :
    Insert (α × β) (NonEmptyHashMap α β) := ⟨fun p m => m.insert p.1 p.2⟩

@[inline] instance {α : Type u} {β : Type v} [BEq α] [Hashable α] [Inhabited α] [Inhabited β] :
    Inhabited (NonEmptyHashMap α β) := ⟨singleton default default⟩

@[inline] def containsThenInsert {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) (v : β) : Bool × NonEmptyHashMap α β :=
  if m.headKey == k then
    (true, ⟨k, v, m.tail⟩)
  else
    let res := m.tail.containsThenInsert k v
    (res.1, ⟨m.headKey, m.headVal, res.2⟩)

@[inline] def containsThenInsertIfNew {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) (v : β) : Bool × NonEmptyHashMap α β :=
  if m.headKey == k then
    (true, m)
  else
    let res := m.tail.containsThenInsertIfNew k v
    (res.1, ⟨m.headKey, m.headVal, res.2⟩)

@[inline] def getThenInsertIfNew? {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) (v : β) : Option β × NonEmptyHashMap α β :=
  if m.headKey == k then
    (some m.headVal, m)
  else
    let res := m.tail.getThenInsertIfNew? k v
    (res.1, ⟨m.headKey, m.headVal, res.2⟩)

/-- Converts a `Std.HashMap` to `Option (NonEmptyHashMap α β)` by taking the first entry
encountered during iteration as `(headKey, headVal)`. -/
@[inline] def ofHashMap? {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : Std.HashMap α β) : Option (NonEmptyHashMap α β) :=
  let first? : Option (α × β) :=
    Id.run (m.forIn (m := Id) (fun k v _ => pure (.done (some (k, v)))) none)
  match first? with
  | none => none
  | some (k, v) => some ⟨k, v, m.erase k⟩

/-- Uses `Std.HashMap.ofList`. If `xs` contains duplicate keys wrt `==`, the last occurrence wins. -/
@[inline] def ofNonEmptyList {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (xs : NonEmptyList (α × β)) : NonEmptyHashMap α β :=
  let tail := Std.HashMap.ofList xs.tail
  if tail.contains xs.head.1 then
    match ofHashMap? tail with
    | some res => res
    | none => ⟨xs.head.1, xs.head.2, tail⟩
  else
    ⟨xs.head.1, xs.head.2, tail⟩

@[inline] def ofList? {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (xs : List (α × β)) : Option (NonEmptyHashMap α β) :=
  match xs with
  | [] => none
  | x :: tail =>
    let m := Std.HashMap.ofList tail
    if m.contains x.1 then
      some (match ofHashMap? m with | some res => res | none => ⟨x.1, x.2, m⟩)
    else
      some ⟨x.1, x.2, m⟩

@[inline] def ofArray? {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (xs : Array (α × β)) : Option (NonEmptyHashMap α β) :=
  if h : 0 < xs.size then
    let init : NonEmptyHashMap α β := ⟨xs[0].1, xs[0].2, Std.HashMap.emptyWithCapacity xs.size⟩
    some (xs.foldl (fun acc x => acc.insert x.1 x.2) init (start := 1))
  else
    none

@[inline] def contains {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) : Bool :=
  m.headKey == k || m.tail.contains k

@[inline] instance {α : Type u} {β : Type v} [BEq α] [Hashable α] :
    Membership α (NonEmptyHashMap α β) where
  mem m k := (m.headKey == k) = true ∨ k ∈ m.tail

@[inline] instance {α : Type u} {β : Type v} [BEq α] [Hashable α]
    {m : NonEmptyHashMap α β} {k : α} : Decidable (k ∈ m) :=
  inferInstanceAs (Decidable ((m.headKey == k) = true ∨ k ∈ m.tail))

@[inline] def erase? {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) : Option (NonEmptyHashMap α β) :=
  let tail' := m.tail.erase k
  if m.headKey == k then
    ofHashMap? tail'
  else
    some ⟨m.headKey, m.headVal, tail'⟩

@[inline] def size {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) : Nat :=
  if m.tail.contains m.headKey then m.tail.size else m.tail.size + 1

@[inline] def get? {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) : Option β :=
  if m.headKey == k then some m.headVal else m.tail.get? k

@[inline] def get {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) (h : k ∈ m) : β :=
  if hhead : m.headKey == k then
    m.headVal
  else
    m.tail.get k (by
      rcases h with h1 | h2
      · exact absurd h1 hhead
      · exact h2)

@[inline] def getD {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) (fallback : β) : β :=
  if m.headKey == k then m.headVal else m.tail.getD k fallback

@[inline] def get! {α : Type u} {β : Type v} [BEq α] [Hashable α] [Inhabited β]
    (m : NonEmptyHashMap α β) (k : α) : β :=
  if m.headKey == k then m.headVal else m.tail.get! k

@[inline] instance {α : Type u} {β : Type v} [BEq α] [Hashable α] :
    GetElem? (NonEmptyHashMap α β) α β (fun m k => k ∈ m) where
  getElem m k h := m.get k h
  getElem? m k := m.get? k
  getElem! m k := m.get! k

@[inline] def getKey? {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) : Option α :=
  if m.headKey == k then some m.headKey else m.tail.getKey? k

@[inline] def getKey {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) (h : k ∈ m) : α :=
  if hhead : m.headKey == k then
    m.headKey
  else
    m.tail.getKey k (by
      rcases h with h1 | h2
      · exact absurd h1 hhead
      · exact h2)

@[inline] def getKeyD {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) (fallback : α) : α :=
  if m.headKey == k then m.headKey else m.tail.getKeyD k fallback

@[inline] def getKey! {α : Type u} {β : Type v} [BEq α] [Hashable α] [Inhabited α]
    (m : NonEmptyHashMap α β) (k : α) : α :=
  if m.headKey == k then m.headKey else m.tail.getKey! k

@[inline] def modify {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) (f : β → β) : NonEmptyHashMap α β :=
  if m.headKey == k then
    ⟨m.headKey, f m.headVal, m.tail⟩
  else
    ⟨m.headKey, m.headVal, m.tail.modify k f⟩

@[inline] def alter? {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (k : α) (f : Option β → Option β) : Option (NonEmptyHashMap α β) :=
  if m.headKey == k then
    match f (some m.headVal) with
    | some v' => some ⟨m.headKey, v', m.tail.erase k⟩
    | none => ofHashMap? (m.tail.erase k)
  else
    some ⟨m.headKey, m.headVal, m.tail.alter k f⟩

@[inline] def foldM {α : Type u} {β : Type v} [BEq α] [Hashable α]
    {m : Type w → Type w'} [Monad m] {γ : Type w}
    (f : γ → α → β → m γ) (init : γ) (mp : NonEmptyHashMap α β) : m γ := do
  let acc ← f init mp.headKey mp.headVal
  if mp.tail.contains mp.headKey then
    mp.tail.foldM (fun b k v => if mp.headKey == k then pure b else f b k v) acc
  else
    mp.tail.foldM f acc

@[inline] def fold {α : Type u} {β : Type v} [BEq α] [Hashable α] {γ : Type w}
    (f : γ → α → β → γ) (init : γ) (mp : NonEmptyHashMap α β) : γ :=
  let acc := f init mp.headKey mp.headVal
  if mp.tail.contains mp.headKey then
    mp.tail.fold (fun b k v => if mp.headKey == k then b else f b k v) acc
  else
    mp.tail.fold f acc

@[inline] def forM {α : Type u} {β : Type v} [BEq α] [Hashable α]
    {m : Type w → Type w'} [Monad m]
    (f : α → β → m PUnit) (mp : NonEmptyHashMap α β) : m PUnit := do
  f mp.headKey mp.headVal
  if mp.tail.contains mp.headKey then
    mp.tail.forM (fun k v => if mp.headKey == k then pure ⟨⟩ else f k v)
  else
    mp.tail.forM f

@[inline] def forIn {α : Type u} {β : Type v} [BEq α] [Hashable α]
    {m : Type w → Type w'} [Monad m] {γ : Type w}
    (f : α → β → γ → m (ForInStep γ)) (init : γ) (mp : NonEmptyHashMap α β) : m γ := do
  match ← f mp.headKey mp.headVal init with
  | .done b => return b
  | .yield b =>
    if mp.tail.contains mp.headKey then
      mp.tail.forIn (fun k v acc => if mp.headKey == k then pure (.yield acc) else f k v acc) b
    else
      mp.tail.forIn f b

@[inline] instance {α : Type u} {β : Type v} [BEq α] [Hashable α] {m : Type w → Type w'} [Monad m] :
    ForIn m (NonEmptyHashMap α β) (α × β) where
  forIn mp init f := mp.forIn (fun k v acc => f (k, v) acc) init

@[inline] instance {α : Type u} {β : Type v} [BEq α] [Hashable α] {m : Type w → Type w'} [Monad m] :
    ForM m (NonEmptyHashMap α β) (α × β) where
  forM mp f := mp.forM (fun k v => f (k, v))

@[inline] instance {α : Type u} {β : Type v} [BEq α] [Hashable α] {m : Type w → Type w'} [Monad m] :
    ForIn m (NonEmptyHashMap α β) (α × β) where
  forIn mp init f := mp.forIn (fun k v acc => f (k, v) acc) init

@[inline] def toList {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) : List (α × β) :=
  if m.tail.contains m.headKey then
    (m.headKey, m.headVal) :: m.tail.toList.filter (fun p => !(m.headKey == p.1))
  else
    (m.headKey, m.headVal) :: m.tail.toList

@[inline] def toArray {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) : Array (α × β) :=
  m.fold (fun acc k v => acc.push (k, v)) (Array.emptyWithCapacity m.size)

@[inline] def keys {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) : List α :=
  if m.tail.contains m.headKey then
    m.headKey :: m.tail.keys.filter (fun k => !(m.headKey == k))
  else
    m.headKey :: m.tail.keys

@[inline] def keysArray {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) : Array α :=
  m.fold (fun acc k _ => acc.push k) (Array.emptyWithCapacity m.size)

@[inline] def values {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) : List β :=
  if m.tail.contains m.headKey then
    m.fold (fun acc _ v => v :: acc) []
  else
    m.headVal :: m.tail.values

@[inline] def valuesArray {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) : Array β :=
  m.fold (fun acc _ v => acc.push v) (Array.emptyWithCapacity m.size)

@[inline] def map {α : Type u} {β : Type v} {γ : Type w} [BEq α] [Hashable α]
    (f : α → β → γ) (m : NonEmptyHashMap α β) : NonEmptyHashMap α γ :=
  ⟨m.headKey, f m.headKey m.headVal, m.tail.map f⟩

@[inline] def filter? {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (f : α → β → Bool) (m : NonEmptyHashMap α β) : Option (NonEmptyHashMap α β) :=
  let tail' := m.tail.filter f
  if f m.headKey m.headVal then
    some ⟨m.headKey, m.headVal, tail'⟩
  else
    ofHashMap? tail'

@[inline] def filterMap? {α : Type u} {β : Type v} {γ : Type w} [BEq α] [Hashable α]
    (f : α → β → Option γ) (m : NonEmptyHashMap α β) : Option (NonEmptyHashMap α γ) :=
  let tail' := m.tail.filterMap f
  match f m.headKey m.headVal with
  | some v' => some ⟨m.headKey, v', tail'⟩
  | none => ofHashMap? tail'

@[inline] def all {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (p : α → β → Bool) : Bool :=
  p m.headKey m.headVal &&
    if m.tail.contains m.headKey then
      m.tail.all (fun k v => m.headKey == k || p k v)
    else
      m.tail.all p

@[inline] def any {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (m : NonEmptyHashMap α β) (p : α → β → Bool) : Bool :=
  p m.headKey m.headVal ||
    if m.tail.contains m.headKey then
      m.tail.any (fun k v => !(m.headKey == k) && p k v)
    else
      m.tail.any p

/-- Entries in `b` override entries in `a` on key collisions. -/
@[inline] def union {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (a b : NonEmptyHashMap α β) : NonEmptyHashMap α β :=
  let u := (a.tail ∪ b.tail).erase b.headKey
  let u := if b.contains a.headKey then u else u.insert a.headKey a.headVal
  ⟨b.headKey, b.headVal, u⟩

instance {α : Type u} {β : Type v} [BEq α] [Hashable α] :
    Union (NonEmptyHashMap α β) := ⟨union⟩

/-- Keeps entries from `a` whose keys are present in `b`. -/
@[inline] def inter? {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (a b : NonEmptyHashMap α β) : Option (NonEmptyHashMap α β) :=
  let base := a.tail ∩ b.tail
  let base :=
    match a.tail.get? b.headKey with
    | some v => base.insert b.headKey v
    | none => base
  let base := if b.contains a.headKey then base.insert a.headKey a.headVal else base
  ofHashMap? base

/-- Keeps entries from `a` whose keys are absent from `b`. -/
@[inline] def diff? {α : Type u} {β : Type v} [BEq α] [Hashable α]
    (a b : NonEmptyHashMap α β) : Option (NonEmptyHashMap α β) :=
  let tailDiff := (a.tail \ b.tail).erase b.headKey
  if b.contains a.headKey then
    ofHashMap? tailDiff
  else
    some ⟨a.headKey, a.headVal, tailDiff⟩

@[inline] instance {α : Type u} {β : Type v} [BEq α] [Hashable α] [BEq β] :
    BEq (NonEmptyHashMap α β) where
  beq a b := a.size == b.size && a.all (fun k v => b.get? k == some v)

/-- Order-independent hash using XOR over key-value hashes. -/
@[inline] instance {α : Type u} {β : Type v} [BEq α] [Hashable α] [Hashable β] :
    Hashable (NonEmptyHashMap α β) where
  hash m := m.fold (init := 0) (fun acc k v => acc ^^^ mixHash (hash k) (hash v))

instance {α : Type u} {β : Type v} [BEq α] [Hashable α] [Repr α] [Repr β] :
    Repr (NonEmptyHashMap α β) where
  reprPrec m prec := reprPrec m.toHashMap prec

end NonEmptyHashMap

end NonEmpty.HashMap

module

public import Cryptis

/-! Association lists keyed by terms, in pure and mutable (`Impure`) form. -/

@[expose] public section

namespace CryptisExamples.AList

open Cryptis Iris Iris.HeapLang

namespace Pure

@[rocq_alias cryptis.examples.alist.Pure.empty]
def empty : Val := hl_val% λ _, none()

@[rocq_alias cryptis.examples.alist.Pure.find]
def find : Val := hl_val%
  λ kvs k,
    let res := &findList (λ kv, &HL.eqTerm (fst(kv)) k) kvs;
    match res with
    | some(res) => some(snd(res))
    | none() => none()

@[rocq_alias cryptis.examples.alist.Pure.insert]
def insert : Val := hl_val% λ kvs k v, some(((k, v), kvs))

@[rocq_alias cryptis.examples.alist.Pure.delete]
def delete : Val := hl_val%
  λ kvs k, &filterList (λ p, ~ (&HL.eqTerm k (fst(p)))) kvs

end Pure

namespace Impure

@[rocq_alias cryptis.examples.alist.Impure.new]
def new : Val := hl_val% λ _, ref(&Pure.empty #())

@[rocq_alias cryptis.examples.alist.Impure.find]
def find : Val := hl_val% λ l k, &Pure.find (!l) k

@[rocq_alias cryptis.examples.alist.Impure.insert]
def insert : Val := hl_val% λ l k v, l ← &Pure.insert (!l) k v

@[rocq_alias cryptis.examples.alist.Impure.delete]
def delete : Val := hl_val% λ l k, l ← &Pure.delete (!l) k

end Impure

end CryptisExamples.AList

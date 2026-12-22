module

public import Iris.HeapLang.Lib.TicketLock
public import CryptisExamples.AList.Impl
public import CryptisExamples.RPC.Impl

/-! Implementation of the encrypted key-value store case study (`Store`).

Clients interact with a remote server over RPC using `create`, `store`, `load`, and `close`.
The server maintains a mutable association list of per-client databases protected by ticket locks. -/

@[expose] public section

namespace CryptisExamples.Store

open Cryptis Iris Iris.HeapLang CryptisExamples.RPC

/-- The namespace of the store case study. -/
@[rocq_alias cryptis.examples.store.dbN]
def dbN : Namespace := nroot.@"db"

namespace Client

@[rocq_alias cryptis.examples.store.Client.connect]
def connect : Val := hl_val%
  λ c skA pkB, &RPC.connect c skA pkB

set_option linter.dupNamespace false in
@[rocq_alias cryptis.examples.store.Client.store]
def store : Val := hl_val%
  λ cs k v,
    &RPC.call cs &(encode (Term.ofNamespace (dbN.@"store"))) (&HL.termOfList [k, v]);
    #()

@[rocq_alias cryptis.examples.store.Client.load]
def load : Val := hl_val%
  λ cs k, &RPC.call cs &(encode (Term.ofNamespace (dbN.@"load"))) k

@[rocq_alias cryptis.examples.store.Client.create]
def create : Val := hl_val%
  λ cs k v,
    &RPC.call cs &(encode (Term.ofNamespace (dbN.@"create"))) (&HL.termOfList [k, v]);
    #()

@[rocq_alias cryptis.examples.store.Client.close]
def close : Val := hl_val%
  λ cs, &RPC.close cs

end Client

namespace Server

@[rocq_alias cryptis.examples.store.Server.start]
def start : Val := hl_val%
  λ k,
    let accounts := &AList.Impure.new #();
    (k, accounts)

@[rocq_alias cryptis.examples.store.Server.handle_store]
def handleStore : Val := hl_val%
  λ db req,
    bind: req := &HL.listOfTerm req in
    list_match [k, v] := req in
    &AList.Impure.insert db k v;
    some(&HL.tint #(0 : Int))

@[rocq_alias cryptis.examples.store.Server.handle_load]
def handleLoad : Val := hl_val%
  λ db k,
    bind: data := &AList.Impure.find db k in
    some(data)

@[rocq_alias cryptis.examples.store.Server.handle_create]
def handleCreate : Val := hl_val%
  λ db req,
    bind: req := &HL.listOfTerm req in
    list_match [k, v] := req in
    match &AList.Impure.find db k with
    | injl(_) =>
      &AList.Impure.insert db k v;
      some(&HL.tint #(0 : Int))
    | injr(_) => none()

@[rocq_alias cryptis.examples.store.Server.conn_handler]
def connHandler : Val := hl_val%
  λ cs db lock,
    &RPC.server cs [
      &RPC.handle &(encode (Term.ofNamespace (dbN.@"store"))) (&handleStore db),
      &RPC.handle &(encode (Term.ofNamespace (dbN.@"load"))) (&handleLoad db),
      &RPC.handle &(encode (Term.ofNamespace (dbN.@"create"))) (&handleCreate db)
    ];
    &TicketLock.release lock

@[rocq_alias cryptis.examples.store.Server.find_client]
def findClient : Val := hl_val%
  λ ss clientKey,
    let clients := snd(ss);
    match &AList.Impure.find clients clientKey with
    | injl(_) =>
      let db := &AList.Impure.new #();
      let lock := &TicketLock.newlock #();
      &AList.Impure.insert clients clientKey (db, lock);
      (db, lock)
    | injr(account) => account

@[rocq_alias cryptis.examples.store.Server.listen]
def listen : Val := hl_val%
  λ c ss,
    let secretKey := fst(ss);
    let _clients := snd(ss);
    let res := &RPC.listen c;
    let clientKey := snd(res);
    let account := &findClient ss clientKey;
    let db := fst(account);
    let lock := snd(account);
    &TicketLock.acquire lock;
    let cs := &RPC.confirm c secretKey res;
    fork(&connHandler cs db lock)

end Server

end CryptisExamples.Store

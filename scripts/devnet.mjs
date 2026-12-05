// Runs the deployed program on devnet: creates a 40-byte result account it owns, then sends one liquidate and one
// settle, printing each transaction, its compute units and the five words written.
//   node scripts/devnet.mjs <program id> <payer keypair.json>
import { readFileSync } from "node:fs";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction,
} from "@solana/web3.js";

const [programArg, payerPath] = process.argv.slice(2);
const program = new PublicKey(programArg);
const payer = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(payerPath, "utf8"))));
const conn = new Connection("https://api.devnet.solana.com", "confirmed");

const out = Keypair.generate();
const lamports = await conn.getMinimumBalanceForRentExemption(40);
const create = new Transaction().add(SystemProgram.createAccount({
  fromPubkey: payer.publicKey, newAccountPubkey: out.publicKey, lamports, space: 40, programId: program,
}));
console.log("result account", out.publicKey.toBase58(), await sendAndConfirmTransaction(conn, create, [payer, out]));

async function run(name, words) {
  const data = Buffer.alloc(8 * words.length);
  words.forEach((w, i) => data.writeBigUInt64LE(BigInt(w), 8 * i));
  const ix = new TransactionInstruction({ programId: program, keys: [{ pubkey: out.publicKey, isSigner: false, isWritable: true }], data });
  const sig = await sendAndConfirmTransaction(conn, new Transaction().add(ix), [payer]);
  const tx = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
  const acc = await conn.getAccountInfo(out.publicKey);
  const res = [0, 1, 2, 3, 4].map((i) => acc.data.readBigUInt64LE(8 * i).toString());
  console.log(`${name}: ${sig}\n  compute units ${tx.meta.computeUnitsConsumed}, wrote [${res.join(", ")}]`);
}

// Last token sold for 30 USDC against 100 USDC of debt, 25 USDC of insurance: bounty 2, repay 28, insurance 25, LPs 47.
await run("liquidate", [30_000_000, 100, 100, 100_000_000, 200, 500, 200, 25_000_000]);
// The same position with large numbers (10^12 tokens): lean-svm's 128-bit divide.
await run("liquidate (large)", [52_000_000_000, 500_000_000_000, 1_000_000_000_000, 100_000_000_000, 200, 500, 200, 0]);
// Settlement: 60 USDC against 100 of debt, 25 of insurance: 60 repaid, 0 to the owner, 25 insurance, 15 LPs.
await run("settle", [60_000_000, 100_000_000, 25_000_000]);

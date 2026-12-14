// Copyright (C) 2025-26 Category Labs, Inc.
//
// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU General Public License for more details.
//
// You should have received a copy of the GNU General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.

// In haythemsellami/viem at 04a83e04a783932e7aae1bd260d0de7ffa259671,
// run `pnpm install --frozen-lockfile && pnpm build:cjs`, then pass its src directory.
const fs = require('node:fs');
const { execFileSync } = require('node:child_process');
const path = require('node:path');
const { createRequire } = require('node:module');
if (process.argv.length !== 3) {
  console.error('Usage: node scripts/fixtures/generate-monad-transactions.cjs <viem-package-path>');
  process.exit(1);
}
const sdkRevision = execFileSync('git', ['-C', process.argv[2], 'rev-parse', 'HEAD'], { encoding: 'utf8' }).trim();
const sdk = createRequire(path.resolve(process.argv[2], 'package.json'));
const { Transaction, Submission } = sdk('./_cjs/monad/index.js');
const { privateKeyToAccount } = sdk('./_cjs/accounts/index.js');
const { fromRlp, keccak256, parseSignature, toRlp } = sdk('./_cjs/index.js');
const account = privateKeyToAccount(`0x${'0'.repeat(63)}1`);
const to = '0x0000000000000000000000000000000000000002';
const base = { chainId: 20143n, nonce: 0n, gas: 21000n, to, value: 0n,
  maxPriorityFeePerGas: 2000000000n, maxFeePerGas: 50000000000n };
const cases = [
  ['draft-example', { chainId: 143n, nonce: 7n, value: 1000000000000000000n }],
  ['devnet-transfer', {}],
  ['empty-access-list', { accessList: [] }],
  ['access-list', { gas: 25300n, accessList: [{ address: to, storageKeys: [`0x${'0'.repeat(64)}`] }] }],
  ['creation', { to: undefined, data: '0x60006000f3', gas: 100000n }],
  ['wide-fees', { maxFeePerGas: 1n << 200n, maxPriorityFeePerGas: 1n << 140n }],
  ['max-nonce', { nonce: (1n << 64n) - 1n }],
  ['wide-chain-id', { chainId: 1n << 200n }],
  ['execution-transfer', {
    nonce: 7n, to: '0x000000000000000000000000000000000000beef', value: 10n ** 18n,
  }],
  // The initcode returns one STOP byte as the deployed contract.
  ['execution-creation', {
    nonce: 7n, to: undefined, value: 2n * 10n ** 18n, data: '0x60016000f3', gas: 100000n,
  }],
];
// This SDK revision predates the SENDER feature (0x0c). Append it to an SDK
// signing payload with viem's RLP primitives, then sign the extended payload.
const native = fields => `0x40${toRlp(fields).slice(2)}`;
const minimal = hex => `0x${hex.slice(2).replace(/^(00)+/, '')}`;
async function withSender(name, from, declared) {
  const [chainId, features] = fromRlp(`0x${from.signingPayload.slice(4)}`);
  const unsigned = [...features, ['0x0c', declared]];
  const signingPayload = native([chainId, unsigned]);
  const signingHash = keccak256(signingPayload);
  const { r, s, yParity } = parseSignature(await account.sign({ hash: signingHash }));
  const signature = [yParity ? '0x01' : '0x', minimal(r), minimal(s)];
  const signed = unsigned.map(([key, value]) => [key, key === '0x06' ? signature : value]);
  const canonical = native([chainId, signed]);
  return { name, signingPayload, signingHash, canonical, hash: keccak256(canonical),
    submission: native([chainId, signed, []]) };
}
const senderCases = [
  ['sender-transfer', 'devnet-transfer'],
  ['sender-empty-access-list', 'empty-access-list'],
  ['sender-creation', 'creation'],
];
(async () => {
  const vectors = [];
  for (const [name, changes] of cases) {
    const transaction = Transaction.from({ ...base, ...changes });
    const canonical = await Transaction.sign({ account, transaction });
    const signed = Transaction.deserialize(canonical);
    vectors.push({ name, sender: account.address.toLowerCase(), signingPayload: Transaction.serialize(transaction),
      signingHash: Transaction.getSignPayload(transaction), canonical, hash: Transaction.hash(signed),
      submission: Submission.serialize(signed) });
  }
  const sender = account.address.toLowerCase();
  const byName = name => vectors.find(vector => vector.name === name);
  for (const [name, from] of senderCases) {
    vectors.push({ sender, ...(await withSender(name, byName(from), account.address)) });
  }
  // Validly signed, but SENDER names another account, so authentication fails.
  const unauthenticated = [{ signer: sender, declaredSender: to,
    ...(await withSender('sender-mismatch', byName('devnet-transfer'), to)) }];
  const snapshot = JSON.stringify({ sdkRevision, vectors, unauthenticated }, null, 2) + '\n';
  // The C++ and Rust tests all read this one file.
  fs.writeFileSync(path.resolve(__dirname, '../../test/data/monad_type40_vectors.json'), snapshot);
})().catch(error => { console.error(error); process.exitCode = 1; });

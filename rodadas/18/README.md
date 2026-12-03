# Rodada 18 · A árvore de 15 vértices cabe em 21

Todo torneio com pelo menos **21 vértices** contém a árvore orientada que ficou pendente na rodada 17. A construção anterior precisava de **30**. Para essa árvore, a cota de Sumner é **28**. O resultado se estende a uma família infinita de árvores com o mesmo ramo de oito vértices. [Teoremas da família](Sumner_LeafFamily.lean)

## A árvore

Quatro folhas apontam para um centro **h**. A espinha passa por **h → w → v ← u ← g ← p → c**. Além das quatro folhas em **h**, há uma folha **y → g**, duas folhas **a → c**, **b → c**, e uma folha **c → z**. Isso especifica as 14 arestas e os 15 vértices. O teorema verifica uma aplicação injetiva que preserva cada aresta. A otimalidade de 21 para essa árvore continua indeterminada.

## Quantas marcas são necessárias?

Isole os oito vértices **u, g, p, c, y, a, b, z** e marque alguns vértices do torneio. Queremos realizar todo esse ramo com **u** em alguma marca escolhida. Mantendo **p → g**, **p → c**, **a → c**, **b → c** e **c → z**, podemos variar as orientações das duas arestas entre **u, g, y**. A tabela dá o mínimo de marcas que garante a realização para todos os torneios de ordem pelo menos 14.

| Ligação de u | y → g | g → y |
|---|---:|---:|
| g → u | **5** | **3** |
| u → g | **2** | **3** |

Se uma marca tem vizinhos suficientes no sentido exigido para **g**, retiramos a marca, aplicamos o lema dos sete vértices e a recolocamos no papel de **u**. Se isso falha em todas as marcas, cada uma tem ao menos dez vizinhos no sentido oposto. No caso **g → u, y → g**, escolhemos entre cinco marcas um **g** com dois predecessores distintos **p, y** e um sucessor **u**. O vértice **p** dispõe de tantos sucessores que, retiradas as quatro posições ocupadas, podemos escolher **a, b, c, z** com **a → c ← b** e **c → z**. As outras três orientações usam a mesma divisão em casos. [Construção das cópias](Sumner_LeafSlots.lean)

Para ver por que **quatro** marcas podem falhar, forme um triângulo dirigido cujos três vértices dominam um quarto. Marque esses quatro e oriente as arestas entre os blocos das marcas para o restante do torneio. Como **g → u**, se **u** é marcado então **g** também é, e **p → g, y → g** obrigam **p, y** a ser marcados. Nenhum vértice do triângulo tem dois predecessores marcados, e o quarto vértice não tem sucessor marcado para ocupar a posição **u**. Podemos acrescentar quantos vértices externos quisermos. O Lean verifica também os exemplos que atingem os outros três limites. [Prova de otimalidade das marcas](Sumner_LeafSharp.lean)

## Da reserva de marcas à cota para a árvore

O lema da rodada 17 liga a extremidade de um ramo à nova extremidade **w** por duas arestas **w → v ← u** ou **w ← v → u**. Quando o ramo pede **m** marcas em ordem **N**, duas marcas para **w** bastam em ordem **max(N + 2, 3m + 1)**. Aqui **N = 14** e **m ≤ 5**, de modo que bastam **16** vértices. Reservar o centro e suas quatro folhas requer outros cinco. [Lema de ligação](../17/Sumner_TurnLabels.lean)

Mais geralmente, valem as duas orientações da ligação dupla, as quatro escolhas da tabela e um segmento dirigido adicional com **L ≥ 0** vértices entre o centro e a extremidade da ligação dupla. No centro há **A** folhas em sentido oposto à aresta que o liga à cadeia e **B** no mesmo sentido. O total é **n = A + B + L + 11**. Escreva **q = 2** para **L = 0**, ou **q = L + 3** para **L > 0**. A prova vale em toda ordem **M** que satisfaz

- **M ≥ n + 6**;
- **M > max(2A − 1, 0) + max(2(B + q) − 1, 0)**.

Em particular, **2n − 5** satisfaz as duas condições para todos os parâmetros. O exemplo usa **A = 4**, **B = L = 0** e a cota mais precisa dá **M = 21**. [Construção do centro e cálculo do número de vértices](../17/Sumner_InteriorTurn.lean)

## Contexto e próximo problema

A conjectura geral seguia aberta em 3 de dezembro de 2026. A nota comunitária **#1141678** relata trabalho independente de **@tonyseetonydo** sobre árvores com seis vértices internos. Nosso exemplo tem sete. Reid e Wormald já cobrem, entre outros casos, lagartas de diâmetro no máximo quatro e lagartas de espinha dirigida. No exemplo, o diâmetro é oito e a espinha muda de sentido. A consulta não estabeleceu prioridade bibliográfica. [Problema e notas](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Contexto das lagartas, §12](https://www.cs.rhul.ac.uk/home/gutin/paperstsp/t1.pdf)

O próximo caso mantém o mesmo centro e prolonga **g → u** para **g → u₁ → u₂**, com **h → w → v ← u₂**. Essa árvore tem **16** vértices. A construção da rodada 17 exige **33** e a cota de Sumner é **30**. Um alvo preciso é realizar o ramo prolongado com **oito marcas** em todo torneio de ordem **pelo menos 23**. Com esses dois limites, a ligação dupla exige no máximo **25** e o centro com suas quatro folhas completa **30**.

## Reprodução

Use Lean 4.8.0, mathlib v4.8.0, Python 3 e um compilador C++17. A partir da raiz do repositório, execute

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Data/Fintype/Sum.lean Mathlib/Tactic/Linarith.lean
lake env bash ../18/recheck.sh
```

O roteiro recompila os fontes com avisos tratados como erros, confere os axiomas de sete resultados e verifica as declarações do projeto novamente no núcleo do Lean. A busca combinatória independente testa todas as posições da raiz em 408 pares torneio–orientação, as marcas obstruídas em 36 exemplos e a árvore completa em 130 torneios de ordem 21. [Auditoria](Sumner_Audit18.lean) · [Rechecagem no núcleo](Sumner_Replay18.lean) · [Busca independente](check_slots.cpp) · [Registro](verification.log)

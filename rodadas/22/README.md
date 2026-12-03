# Rodada 22 · A árvore de 19 vértices com folhas em sentidos opostos cabe em 24

Todo torneio com pelo menos **24 vértices** contém a árvore de 19 vértices proposta na rodada 21. A meta era 25. O novo vértice de ramificação **v** recebe a aresta de uma folha e envia uma aresta para outra. A cota ótima da árvore continua por determinar. [Prova em Lean](Sumner_MixedBend.lean)

## A árvore e a escolha de v

O núcleo tem sete vértices e arestas **p → g**, **y → g**, **p → c**, **a → c**, **b → c** e **c → z**. A ele se liga o caminho **g → u₁ → u₂ → u₃ → v ← w ← h**. Quatro folhas apontam para **h**. Completam a árvore as duas folhas **x → v → y′**. Todas essas posições são distintas.

1. Escolha **h** com quatro predecessores e oito sucessores. Retire **h** com os quatro predecessores que servirão de folhas. Marque os oito sucessores como candidatos a **w**. O torneio restante tem pelo menos **19** vértices.
2. Existe uma aresta **w → v** saindo de uma marca e chegando a um vértice com pelo menos **nove predecessores e um sucessor**. Para ver isso, descarte temporariamente da escolha de **v** o possível vértice de grau de saída zero. Restam pelo menos 18 vértices e sete marcas. Uma contagem de arestas garante entre eles uma aresta de uma dessas marcas até um vértice com nove predecessores. Esse vértice tem um sucessor no torneio de 19.
3. Reserve um predecessor de **v** distinto de **w** para a folha que entra e um sucessor para a folha que sai. Ao retirar **w**, **v** e essas duas folhas, restam pelo menos **15** vértices e sete predecessores disponíveis para **u₃**. O lema da rodada 21 encaixa aí o ramo de dez vértices. [Lema dos graus](Sumner_MixedScore.lean) · [Reserva e encaixe](Sumner_MixedBend.lean) · [Ramo de dez vértices](../21/Sumner_LeanRun.lean)

## Até onde o argumento vale

Escreva **r** para o número de vértices acrescentados entre **g** e a aresta que entra em **v**, **t** para o número de folhas que entram em **v** e **u** para o de folhas que saem. A árvore tem **n = r + t + u + 14** vértices. Em todas as linhas mantemos as quatro folhas entrando em **h** e as duas setas do caminho entrando em **v**.

| Família | Ordem suficiente do torneio | Alcance |
|---|---:|---|
| Trecho dirigido como no exemplo, com uma folha saindo de v | **2n − 14** | u = 1, t ≥ 1 e r + t ≥ 2 |
| Mesmo trecho dirigido, com quantidades independentes de folhas em v | **2n − 9** | r, t ≥ 0 e u ≥ 1 |
| Cada uma das r arestas do trecho interno orientada livremente | **2n − 2** | r, t, u ≥ 0. A aresta entre g e a folha y também pode ter qualquer sentido |

Para tratar números arbitrários de folhas que saem, uma segunda construção escolhe **v primeiro**. Dentro dos predecessores de **v**, escolhemos **h**, as quatro folhas de **h** e **w**. Isso preserva todos os sucessores de **v** para a próxima etapa. O mesmo argumento aceita qualquer ramo enraizado para o qual conheçamos o tamanho de torneio e o número de marcas suficientes. A terceira linha usa essa propriedade com o teorema de orientações da rodada 20. [Construção e contagem da família](Sumner_BendFirst.lean) · [Interpretação das orientações do caminho](../20/Sumner_SpineTrace.lean)

## Um limiar exato no passo dos graus

Para **k ≥ 7** e **u ≥ 1**, marque pelo menos **k + 2u − 3** vértices. Quando o torneio tem pelo menos **2k + 2u − 1** vértices, alguma marca aponta para um vértice com grau de entrada pelo menos **k** e grau de saída pelo menos **u**.

Esse limiar para a ordem do torneio é exato. Com um vértice a menos, tome dois torneios regulares de ordens **2k − 1** e **2u − 1**, com todas as arestas do primeiro para o segundo. Cada vértice do primeiro tem apenas **k − 1** predecessores. Cada vértice do segundo tem apenas **u − 1** sucessores. Mesmo marcando todos os vértices, a etapa de seleção falha.

No exemplo, são **oito marcas**, **k = 9** e **u = 1**. O limiar exato de 19 vale para essa etapa. O argumento não determina se uma construção diferente pode encaixar a árvore inteira em 23 vértices. [Prova e exemplos extremos](Sumner_MixedScoreSharp.lean)

## Literatura e próximo caso

Na árvore de 19 vértices há dez folhas. Inverta todas as setas e escolha como raiz a folha **y′**, então de grau de entrada zero. A única componente com arestas orientadas em direção à raiz é **z → c → p**. No Lema 15 de Dross e Havet, sua contribuição é dois, o que dá **19 + 10 − 1 + 2 = 30** para essa aplicação. A prioridade bibliográfica da cota 24 e do lema com marcas permanece indeterminada. [Dross e Havet, Lema 15](https://arxiv.org/pdf/1812.05167)

**Próximo caso.** Conservar as duas folhas em sentidos opostos em **v** e acrescentar uma folha apontando para **u₂**. A árvore passa a ter **20 vértices** e duas ramificações no interior do caminho. O alvo inicial é **26**. Um ponto de partida é estimar quantas marcas bastam para encaixar o ramo terminado em **u₃** depois de acrescentar essa folha, permitindo reutilizar o lema da ramificação em **v**.

## Reprodução

Com Lean 4.8.0, mathlib v4.8.0, Python 3 e C++17, execute a partir da raiz do repositório

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Data/Fintype/Sum.lean Mathlib/Tactic/Linarith.lean
lake env bash ../22/recheck.sh
```

O roteiro recompila os fontes com avisos tratados como erros, audita os axiomas de 14 teoremas e repete a verificação no núcleo do Lean. A busca independente confere o critério de graus nos **2.131.019** torneios rotulados de ordens 1 a 7, verifica a obstrução em 70 pares de parâmetros e testa todas as posições e arestas da árvore de 19 em 130 torneios de ordem 24. Há também 240 testes da família dirigida e 1.674 testes com orientações variadas no caminho. [Auditoria](Sumner_Audit22.lean) · [Rechecagem](Sumner_Replay22.lean) · [Testes independentes](check_mixed.cpp) · [Registro](verification.log)

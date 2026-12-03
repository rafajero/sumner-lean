# Rodada 16 · Uma cadeia dirigida de comprimento arbitrário ligada ao ramo marcado

Provamos a cota de Sumner para uma família infinita de árvores orientadas. O comprimento da cadeia e o número de folhas em uma de suas extremidades podem variar independentemente. Em uma das duas orientações da folha marcada, a mesma construção economiza pelo menos quatro vértices do torneio.

## Qual é a árvore?

Parta dos sete vértices distintos da rodada 15. As arestas são **p → g**, **p → c**, **x₁ → c**, **x₂ → c**, **c → w** e uma aresta entre **g** e a folha **y**. Acrescente um vértice **h**, uma cadeia com **k + 1** vértices novos entre **h** e **g**, e **a + b** folhas particulares em **h**. Os parâmetros **a**, **b**, **k** podem ser zero.

A aresta de **h** ao primeiro vértice da cadeia admite os dois sentidos. Do primeiro vértice até **g**, as arestas da cadeia seguem todas no mesmo sentido, também escolhido livremente. Das folhas em **h**, **b** têm a mesma orientação da aresta que liga **h** à cadeia, vista a partir de **h**. As outras **a** têm a orientação oposta. A árvore tem **n = a + b + k + 9** vértices. Quando **h** tem pelo menos uma folha particular, há **k + 5** vértices internos.

| Orientação da folha em g | Ordem suficiente para todo a, b, k | Quando a ≥ 1 |
|---|---:|---:|
| y → g | 2n − 2 | 2n − 3 |
| g → y | 2n − 6 | 2n − 7 |

Para **a = 5**, **b = 0**, **k = 1**, tome cinco folhas entrando em **h**, a cadeia **h → u → v → g** e a folha **g → y**. Essa árvore tem **15 vértices**, dos quais **seis são internos**. Todo torneio com pelo menos **23 vértices** contém uma cópia. A cota de Sumner para essa ordem é **28**. A otimalidade das cotas da tabela para a árvore completa permanece indeterminada. [Enunciados com aplicações injetivas e exemplo](Sumner_LabelledGraft.lean)

## Como a cadeia se encaixa

1. Escolha **h** com vizinhos suficientes de cada lado para reservar suas folhas e um conjunto **B** na direção da aresta que o liga à cadeia. Todos os vértices de **B** são candidatos a receber o vizinho de **h**.
2. Dentro de **B**, reserve um caminho dirigido com **k + 1** vértices e **m** candidatos distintos para **g**, todos fora do caminho e na direção correta em relação à sua ponta. Bastam **k + 2m** vértices em **B**. A prova insere um predecessor sem trocar a ponta quando isso é possível. No outro caso, a ponta domina todos os vértices livres, o que permite alongar o caminho e escolher outra ponta com **m** sucessores livres. A reversão do torneio dá o outro sentido da cadeia.
3. Retire **h**, suas folhas e os vértices do caminho. Os **m** candidatos continuam disponíveis. Para **y → g**, quatro marcas em pelo menos oito vértices garantem uma cópia do ramo. Para **g → y**, bastam três marcas em pelo menos nove vértices. O teorema da rodada 15 realiza **g** em uma das marcas e completa a árvore no torneio restante. [Caminho e candidatos](Sumner_PathFan.lean) · [Lema geral de composição](Sumner_Graft.lean) · [Certificados da rodada 15](../15/README.md)

O lema de composição também aceita outros padrões enraizados. Basta garantir que, em qualquer torneio com pelo menos **N** vértices, qualquer conjunto de **m ≥ 1** marcas contém uma raiz viável. Para um torneio de ordem **M**, nossa construção requer **M ≥ a + b + k + 2 + N** e **M > max(0, 2a − 1) + max(0, 2(b + k + 2m) − 1)**.

## Relação com resultados anteriores

O limiar **k + 2m** do caminho com **m** sucessores privados já decorre do Teorema 12 de Dross e Havet, aplicado à arborescência com **k + 1 + m** vértices e **m** folhas de saída. A construção que impede reduzir esse limiar em um vértice também aparece em Benford e Montgomery. Tomam-se **k** vértices dominando um torneio regular de ordem **2m − 1**. A ponta do caminho no bloco regular tem apenas **m − 1** sucessores. Se a ponta estiver no outro bloco, os **k + 1** vértices do caminho teriam de caber nele. A rodada formaliza as duas direções e combina o limiar com a raiz marcada para obter os resultados da tabela. A prioridade bibliográfica das cotas para a família completa permanece em aberto. [Dross e Havet, Teorema 12](https://arxiv.org/pdf/1812.05167) · [Benford e Montgomery, exemplo após o Teorema 1.2](https://rhmontgomery.warwick.ac.uk/papers/25treeswithfewleaves.pdf) · [Otimalidade formal do lema auxiliar](Sumner_FanSharp.lean)

## Verificação e reprodução

A função que realiza a árvore é uma injeção de um tipo com exatamente **n** elementos no conjunto de vértices do torneio. O enunciado enumera todas as arestas que essa injeção deve preservar. A verificação usa Lean 4.8.0 e mathlib v4.8.0. O roteiro recompila as dependências em diretório temporário, trata avisos como erros, audita os axiomas de 15 teoremas e submete as declarações do projeto ao núcleo do Lean. [Auditoria](Sumner_Audit16.lean) · [Rechecagem pelo núcleo](Sumner_Replay16.lean) · [Registro integral](verification.log)

Uma verificação independente enumera todos os **33.867 torneios rotulados** de ordens um a seis. Para cada comprimento de caminho, calcula o maior número de sucessores privados possíveis e verifica o pior caso entre os torneios de cada ordem. Para o exemplo de 15 vértices, confere a injetividade e as 14 arestas de uma cópia concreta no torneio transitivo, no cíclico e em 256 torneios pseudoaleatórios de ordem 23. [Verificação combinatória](check_family.py)

A partir da raiz do repositório, com Python 3.10 ou posterior, execute

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Data/Fintype/Sum.lean Mathlib/Tactic/Linarith.lean
lake env bash ../16/recheck.sh
```

Em 3 de dezembro de 2026, o projeto ainda classificava a conjectura geral como aberta. A nota comunitária **#1136033**, de **@tonyseetonydo**, registra progresso independente com seis vértices internos. A identificação de alguma das classes restantes com esta família exigiria comparar também as orientações e multiplicidades de folhas. [Página da conjectura](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)

**Próximo passo.** Permitir uma mudança de sentido em posição arbitrária no interior da cadeia até **g**. O primeiro teste é descobrir quantos candidatos para **g** podem ser preservados se a inversão ocorrer a uma aresta da ponta.

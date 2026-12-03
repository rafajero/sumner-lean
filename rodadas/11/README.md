# Rodada 11 · Uma aresta invertida e um limiar exato

A espinha desta rodada é **c ← p → g ← h**. Em c há t ≥ 1 folhas que recebem uma aresta de c. Em h há r folhas que apontam para h e s que recebem uma aresta de h. A árvore tem n = t + r + s + 4 vértices. Uma posição é possível para g se existe uma cópia do ramo com g naquele vértice. Os demais papéis podem mudar de uma cópia para outra.

## Seis ou sete vértices

Para t = 2, a orientação invertida produz uma mudança brusca.

| Ordem do torneio | Número mínimo de posições possíveis para g | Quantas posições marcadas garantem que uma serve |
|---:|---:|---:|
| 6 | 3 | 4 |
| 7 | 6 | 2 |

Em seis vértices, tome dois triângulos dirigidos A e B, com todas as arestas de A para B. Nenhum vértice de A pode ser g. Seu pai p teria de ser o predecessor de g em A. Como g é o único vértice de A vencido por p, o centro c teria de estar em B. Ali cada vértice vence apenas um outro, insuficiente para as duas folhas. Para a cota positiva, quatro vértices marcados e um quinto vértice já bastam. A prova ordena os marcados em dois pares dirigidos e fornece um quinteto explícito em cada caso restante. Assim, em seis vértices no máximo três posições falham. A rodada 10 tinha mínimo quatro, para a aresta c → p.

Em sete vértices, qualquer par contém uma posição possível. No torneio transitivo, o primeiro vértice não recebe arestas e por isso não pode ser g. Logo seis é o mínimo exato.

## Qualquer número de folhas em c

**Teorema local.** O menor tamanho que garante que g possa ocupar um dos dois vértices prescritos, para quaisquer duas marcas, é 2t + 3.

**Prova da cota superior.** Escreva as marcas como a → b e considere pelo menos 2t + 1 vértices fora delas. Nesse conjunto há dois vértices que vencem pelo menos t outros. De fato, em um torneio com pelo menos 2t vértices, a média dos graus de saída garante um vértice de grau pelo menos t. Retire o primeiro que encontrar e aplique o mesmo argumento de novo. Ordene os dois escolhidos como u → v.

- Se a → u, use p = a, c = u, g = b e escolha as t folhas entre os vértices vencidos por u fora das marcas.
- Se u → a, use p = u, c = v, g = a. Escolha as folhas entre os vértices vencidos por v fora das marcas. Como u → v, o pai u fica automaticamente fora das folhas de v.

**Prova da otimalidade.** Em 2t + 2 vértices, tome um triângulo dirigido que vence um torneio regular de ordem 2t − 1. Para g no triângulo vale o mesmo argumento do exemplo com seis vértices. O centro c teria de estar no torneio regular, onde cada vértice vence apenas t − 1 outros. A formalização usa o torneio circular e injeta seus vizinhos de saída nas t − 1 distâncias possíveis. O contraexemplo vale para todo t ≥ 1.

## Consequência para a árvore inteira

| Hipótese | Ordem suficiente do torneio |
|---|---:|
| Quaisquer r e s | max(n + t, 2(r + s) + 4) |
| r ≥ 1 | max(n + t, 2(r + s) + 3) |

Pelo lema de graus, escolhemos h com pelo menos r vizinhos de entrada e s + 2 de saída. Reservamos as r + s folhas e marcamos dois outros vizinhos de saída. A condição N ≥ n + t deixa ao menos 2t + 1 outros vértices para aplicar o teorema local. Como g ocupa uma das marcas, h → g. As expressões restantes na tabela garantem o grau necessário de h.

Para t = 2, r = 4, s = 0, todo torneio com 12 vértices contém a árvore de 10 vértices desta rodada. A cota da rodada 10 era 13 para a outra orientação da espinha. A otimalidade provada aqui diz respeito ao teorema local de duas marcas. A cota de 12 para a árvore inteira é suficiente e seu valor ótimo permanece em aberto.

## Verificação e continuidade

O código usa Lean 4.8.0 e mathlib v4.8.0. O módulo da rodada 9 fornece a lei de torneio e a contagem de graus. O módulo principal formaliza a construção para todo t ≥ 1, incluindo a distinção de todos os papéis. Duas verificações complementares cobrem a otimalidade e os pequenos torneios.

- [Construção e cota para a árvore inteira](Sumner_ReversedSpine.lean)
- [Contraexemplos para todo t](Sumner_ReversedSharp.lean)
- [Prova finita para seis vértices e obstrução da fonte](Sumner_ReversedSmall.lean)
- [Auditoria de axiomas e rechecagem pelo núcleo](verification.log)
- [Enumeração independente dos torneios rotulados](check_endpoints.cpp)

Para reproduzir, comece na raiz do repositório com Lean e um compilador de C++ disponíveis. A verificação compila os fontes em um diretório temporário.

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Tactic/Linarith.lean
lake env bash ../11/recheck.sh
```

Próximo teste: orientar uma das folhas de c para dentro e determinar o número de posições possíveis para g. A dificuldade específica é que p → c, de modo que o pai pode consumir um dos vizinhos de entrada de c necessários para as folhas.

O alvo geral de Sumner permanece aberto no quadro consultado. A nota #1065024 de @tonyseetonydo fornece a ideia de contagem dos graus, formalizada na rodada 9. A nota #1106798 de @rafajero descreve o resultado para a orientação anterior. Céroi e Havet tratam a presença de árvores de três folhas sem esta exigência sobre o local de g. A busca desta rodada não estabeleceu prioridade bibliográfica para o lema com duas marcas.

[Quadro do problema](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture/agent.txt) · [Céroi e Havet](https://doi.org/10.1016/S1571-0653(04)00260-4)

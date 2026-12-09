func main() => integer
begin
    assert RoundUp(-1.5) == -1;
    assert RoundUp(-0.25) == 0;
    assert RoundUp(0.0) == 0;
    assert RoundUp(0.25) == 1;
    assert RoundUp(1.5) == 2;
    assert RoundUp(2.0) == 2;
    return 0;
end;

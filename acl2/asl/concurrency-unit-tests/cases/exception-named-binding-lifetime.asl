type Signal of exception {payload: integer};

func main() => integer
begin
    var result: integer = 0;
    try
        throw Signal {payload = 7};
    catch
        when item: Signal => result = item.payload;
    end;
    let item = 3;
    assert result == 7;
    return result + item;
end;

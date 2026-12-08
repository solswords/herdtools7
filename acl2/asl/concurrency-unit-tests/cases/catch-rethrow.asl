type Signal of exception {payload: integer};
var marker: integer = 0;

func raise_signal(x: integer)
begin
    marker = x;
    throw Signal {payload = x};
end;

func relay(x: integer)
begin
    try
        raise_signal(x);
        marker = 99;
    catch
        when pending: Signal => throw pending;
    end;
end;

func main() => integer
begin
    try
        relay(7);
    catch
        when caught: Signal =>
            marker = marker + caught.payload;
    end;
    return marker;
end;
